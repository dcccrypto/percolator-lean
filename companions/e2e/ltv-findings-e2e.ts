/**
 * Council lean-ltv-r1 regression (lane lean-ltv-fix): one block per finding, each row states the FIXED behaviour, so it goes RED on the
 * reviewed ELFs (LTV ef20e485 + RC 2d773685) and GREEN on LTV v2 + RC v1.1 4ebe6708. The reviewers' attack scenarios are replayed
 * as written in their evidence (veto-check/ltv-vcheck.ts A0-A14 / B0-B17, risk-evidence/repro.lean, attacker ltv-attack.ts).
 * The v2 ABI only APPENDS accounts (InitVault: root, relayCfg; DepositSenior: market), so the same transactions run on the v1 ELF,
 * which ignores the extra accounts. Every market here is a FeedRelay (mode 1, EWMA 50%) market so both ELFs accept it.
 * Env: as ltv-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, RISK_ID, LTV_ID, FEEDRELAY_ID, RC2_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, trade as coreTrade, marketParamsProblem } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { mockPythBytes, localSetFeed, clusterClock, MOCK_PYTH } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import * as rc from "../client/ltv-rc3.js";
import { RC_CFG_SIZE, deriveRcPda, Dials, RERR } from "../client/ltv-rc3.js";
import * as ltv from "../client/ltv.js";
import { LERR, LTV_CFG_SIZE, SHARE_SIZE, ROOT_SIZE, DEAD_SHARES, deriveLtvPda, parseLtvCfg, parseShare, juniorVal, floorReq, liveClaim, programDataOf, assertVaultBound } from "../client/ltv.js";
import { RELAY_CFG_SIZE, SOURCE_PYTH_V2, initRelay, crank as relayCrank, deriveRelayPda, initRoot, registerSource, derivePushFeed } from "../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const ROOT_SZ = process.env.LTV_ROOT_SIZE ? Number(process.env.LTV_ROOT_SIZE) : ROOT_SIZE; // v3 root = 272 B (144 = the reviewed v2 ELF)
const LANE = process.env.LTV_EXIT_LANE === "1"; // v5: the root declares the RC exit lane (RC-LTV-1 gate 1)
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!), LP_ID = new PublicKey(process.env.LTV_ID!);
const FR = new PublicKey(process.env.FEEDRELAY_ID!), RC2 = new PublicKey(process.env.RC2_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const U = 1_000_000n;
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
// FeedRelay v3: a Pyth source is the push-oracle PDA [shard, feed id] of MOCK_PUSH, registered in the relay root by the registrar (pattern of feedrelay-longrun-e2e.ts)
const MOCK_PUSH = Keypair.generate().publicKey, relayRegistrar = Keypair.generate();
let nextShard = 1, relayRegCount = 0;

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
const errCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected error ${code}`); return false; }
  catch (e: any) { const got = errCode(e); check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + errText(e).replace(/\s+/g, " ").slice(0, 160)} (want ${code})`); return true; }
}
async function expectLand(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string) {
  try { await send(ixs, signers); check(id, true, `${why}: landed`); return true; }
  catch (e: any) { const got = errCode(e); check(id, false, `${why}: REFUSED ${got !== null ? "with " + got + " " : ""}${errText(e).replace(/\s+/g, " ").slice(0, 220)}`); return false; }
}
async function trySend(ixs: TransactionInstruction[], signers: Keypair[]) { try { await send(ixs, signers); return true; } catch { return false; } }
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
async function waitUntil(slot: bigint) { while ((await slotNow()) < slot) await new Promise((r) => setTimeout(r, 300)); }
const usd = (x: bigint) => `${x / U}.${String(x % U).padStart(6, "0").slice(0, 2)}`;
async function writeSource(src: PublicKey, priceE6: bigint) {
  const { slot, unixTs } = await clusterClock(conn);
  await localSetFeed(conn, src, mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}

async function main() {
  console.log(`ltv findings e2e: RPC ${RPC} core ${P.toBase58()} risk ${RP.toBase58()} ltv ${LP_ID.toBase58()} relay ${FR.toBase58()} rc2 ${RC2.toBase58()}`);
  {
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const want = LEAN_CODE.percolator; const sha = crypto.createHash("sha256").update(pdd.subarray(45, 45 + want.len)).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core sha256 ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (d8dee78)`);
    for (const [nm, id, so] of [["risk", RP, process.env.RISK_SO!], ["ltv", LP_ID, process.env.LTV_SO!]] as const) {
      const p = await acct(id); const pd = await acct(new PublicKey(p.subarray(4, 36))); const local = fs.readFileSync(so);
      const h = crypto.createHash("sha256").update(pd.subarray(45, 45 + local.length)).digest("hex");
      console.log(`     ${nm} ELF on chain sha256 ${h} (${local.length} B)`);
    }
  }
  await conservation("C1.conservation-start");

  const [creator, bob, carol, eve, dave, oracle, riskAuth, riskKey, feeSink] = Array.from({ length: 9 }, () => Keypair.generate());
  const tokFor = async (owner: PublicKey, amt = 0n) => { await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: owner, lamports: 20_000_000 })], []); const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const creatorTok = await tokFor(creator.publicKey, 200_000_000n * U), bobTok = await tokFor(bob.publicKey, 20_000n * U), carolTok = await tokFor(carol.publicKey, 20_000n * U);
  const eveTok = await tokFor(eve.publicKey, 20_000n * U), daveTok = await tokFor(dave.publicKey, 20_000n * U);
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: eve.publicKey, lamports: 50_000_000 })], []);

  const params = { initPrice: 100_000_000n, imBps: 3000n, mmBps: 1500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 150n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: feeSink.publicKey };
  const prob = marketParamsProblem(params as any); if (prob) throw new Error(`market params: ${prob}`);
  // FeedRelay v3: one relay root per run (identity root): the registrar registers each source; Pyth source owner = MOCK_PYTH
  await send([initRoot(FR, { authority: funder.publicKey, registrar: relayRegistrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })], []);
  type RM = { market: PublicKey; relayCfg: PublicKey; src: PublicKey; pda: PublicKey };
  const mkRelayMarket = async (o: { alpha?: bigint; initPrice?: bigint; maxStaleness?: bigint; maxOi?: bigint } = {}): Promise<RM> => {
    const rcfg = await newAcct(FR, RELAY_CFG_SIZE), m = await newAcct(P, MARKET_SIZE);
    const shard = nextShard++; const [srcKey, srcBump] = derivePushFeed(MOCK_PUSH, shard, FEED_ID); const src = { publicKey: srcKey };
    const [pda, bump] = deriveRelayPda(FR, rcfg.kp.publicKey); const px = o.initPrice ?? params.initPrice;
    await writeSource(src.publicKey, px);
    const rootIdx = relayRegCount; await send([registerSource(FR, { registrar: relayRegistrar.publicKey, source: src.publicKey, sourceType: SOURCE_PYTH_V2, shard, bump: srcBump })], [relayRegistrar]); relayRegCount++;
    await send([rcfg.ix, m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: pda, params: { ...params, initPrice: px, maxStaleness: o.maxStaleness ?? params.maxStaleness, maxOi: o.maxOi ?? params.maxOi } }),
      initRelay(FR, { cfg: rcfg.kp.publicKey, percolator: P, source: src.publicKey, guardian: oracle.publicKey, feedOrMarket: m.kp.publicKey,
        params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: 60n, maxConfBps: 50n, feedId: FEED_ID, pdaBump: bump, ewmaAlphaBps: o.alpha ?? 5000n, ewmaMaxDevBps: 500n, multBps: 0n, minFundDt: 1n, rootIdx } })], [rcfg.kp, m.kp]);
    return { market: m.kp.publicKey, relayCfg: rcfg.kp.publicKey, src: src.publicKey, pda };
  };
  const mkRawMarket = async (): Promise<RM> => {
    const m = await newAcct(P, MARKET_SIZE);
    await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params })], [m.kp]);
    return { market: m.kp.publicKey, relayCfg: PublicKey.default, src: PublicKey.default, pda: oracle.publicKey };
  };
  const crankIx = (M: RM) => relayCrank(FR, { cfg: M.relayCfg, market: M.market, source: M.src, relayPda: M.pda, percolator: P });
  const dials = (lpAuth: PublicKey): Dials => ({
    lambdaBps: 30_000n, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: 300n,
    thr: [1_000_000_000n, 10_000_000_000n, 100_000_000_000n], lev: [300n, 320n, 333n], epochSlots: 9_000n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1, riskAuth: riskAuth.publicKey, lpAuth, riskKey: riskKey.publicKey });
  const mkRc = async (market: PublicKey, lpAuth: PublicKey, rcProg: PublicKey = RP) => {
    const cfg = await newAcct(rcProg, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [pda, bump] = deriveRcPda(rcProg, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(rcProg, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: pda, bump, dials: dials(lpAuth) })], [cfg.kp, lp.kp]);
    return { cfg: cfg.kp.publicKey, lp: lp.kp.publicKey, pda, prog: rcProg };
  };

  // ================= P: program-id pins (council finding 5). The root is written first; the v1 ELF has no op 7.
  const rootKp = await newAcct(LP_ID, ROOT_SZ);
  const rootIx = (auth: PublicKey) => ltv.initRoot(LP_ID, { root: rootKp.kp.publicKey, authority: auth, programData: programDataOf(LP_ID), percolator: P, riskProgram: RP, feedRelay: FR, oracleGuardian: oracle.publicKey, dialAuth: riskAuth.publicKey, feedOwners: [MOCK_PYTH], exitLane: LANE });
  await expectFail("P1.root-only-by-upgrade-authority", [rootKp.ix, rootIx(eve.publicKey)], [rootKp.kp, eve], LERR.notAuthorized, "eve (not the LTV upgrade authority) writes the program-id root");
  const rootOk = await trySend([rootKp.ix, rootIx(funder.publicKey)], [rootKp.kp]);
  if (!rootOk) await send([rootKp.ix], [rootKp.kp]); // v1 ELF: no InitRoot; keep an (empty) account so the appended slot exists
  console.log(`     root ${rootKp.kp.publicKey.toBase58()} written by InitRoot: ${rootOk}`);
  const ROOT = rootKp.kp.publicKey;
  type Init = { allowOutside?: boolean; percolator?: PublicKey; relayCfg?: PublicKey };
  type VT = { cfg: PublicKey; pda: PublicKey; rc: { cfg: PublicKey; lp: PublicKey; pda: PublicKey; prog: PublicKey }; M: RM };
  const initIx = (M: RM, rcx: VT["rc"], c: PublicKey, pda: PublicKey, bump: number, o: Init = {}) =>
    ltv.initVault(LP_ID, { cfg: c, payer: funder.publicKey, percolator: o.percolator ?? P, dex: DEX, market: M.market, lpPortfolio: rcx.lp, riskProgram: rcx.prog, riskCfg: rcx.cfg, ltvPda: pda, bump,
      allowOutside: o.allowOutside ?? true, cooldown: 150n, floorBps: 2000n, minJunior: 500n * U, juniorOwner: creator.publicKey, root: ROOT, relayCfg: o.relayCfg ?? M.relayCfg });
  const mkVault = async (M: RM, o: Init = {}): Promise<VT> => {
    const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey);
    const rcx = await mkRc(M.market, pda);
    await send([c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, o)], [c.kp]);
    return { cfg: c.kp.publicKey, pda, rc: rcx, M };
  };
  /** InitVault attempt that should be REFUSED by v2 (lands on v1). */
  const badInit = async (id: string, M: RM, rcProg: PublicKey, o: Init, code: number, why: string) => {
    const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M.market, pda, rcProg);
    await expectFail(id, [c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, o)], [c.kp], code, why);
  };
  const MP = await mkRelayMarket();
  await badInit("P2.rc-not-canonical-refused", MP, RC2, {}, LERR.progMismatch, `RC = a second deployment of the same ELF at ${RC2.toBase58().slice(0, 6)}… (its upgrade authority could rewrite LpWithdraw): not the root's RC`);
  await badInit("P3.core-not-canonical-refused", MP, RP, { percolator: RC2 }, LERR.progMismatch, "percProg = an executable that is not the root's Core (v1 forwarded the depositor's signature to whatever cfg.percProg was)");

  // ================= O: FeedRelay TWAP (council finding 4)
  { const MR = await mkRawMarket(); await badInit("O1.raw-oracle-key-market-refused", MR, RP, { relayCfg: MP.relayCfg }, LERR.badOracle, "market priced by a plain oracle key (a creator-held key could push any price within the clamp)"); }
  { const M0 = await mkRelayMarket({ alpha: 0n }); await badInit("O2.relay-without-smoothing-refused", M0, RP, {}, LERR.badOracle, "FeedRelay market with ewmaAlphaBps 0 (raw source, no TWAP)"); }

  const coreOf = (v: VT) => ({ percolator: P, dex: DEX, lpPortfolio: v.rc.lp, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID });
  const outOf = (v: VT, destTok: PublicKey) => ({ ...coreOf(v), cfg: v.cfg, ltvPda: v.pda, riskProgram: RP, riskCfg: v.rc.cfg, rcPda: v.rc.pda, market: v.M.market, destTok });
  const lpOf = async (v: VT) => parsePortfolio(await acct(v.rc.lp));
  const vOf = async (v: VT) => { const f = await lpOf(v); return f.capital + f.totalLockedMm; };
  const cfgOf = async (v: VT) => parseLtvCfg(await acct(v.cfg));
  const jrDep = (v: VT, amount: bigint) => ltv.depositJunior(LP_ID, { ...coreOf(v), cfg: v.cfg, juniorOwner: creator.publicKey, tok: creatorTok, amount });
  const jrWd = (v: VT, amount: bigint) => ltv.withdrawJunior(LP_ID, { ...outOf(v, creatorTok), juniorOwner: creator.publicKey, amount });
  const refreshLp = (v: VT) => refreshLeg(P, { dex: DEX, market: v.M.market, portfolio: v.rc.lp });
  const srIx = async (v: VT, who: Keypair, tok: PublicKey, amount: bigint) => {
    const h = await newAcct(LP_ID, SHARE_SIZE);
    return { h: h.kp.publicKey, ixs: [h.ix, ltv.depositSenior(LP_ID, { ...coreOf(v), cfg: v.cfg, holder: h.kp.publicKey, holderSigns: true, depositor: who.publicKey, depositorTok: tok, amount, market: v.M.market })], signers: [who, h.kp] };
  };
  const srDep = async (v: VT, who: Keypair, tok: PublicKey, amount: bigint, pre: TransactionInstruction[] = []) => {
    const d = await srIx(v, who, tok, amount); await send([...pre, ...d.ixs], d.signers); return d.h;
  };
  const req = (v: VT, holder: PublicKey, who: Keypair, shares: bigint) => ltv.requestRedeem(LP_ID, { cfg: v.cfg, holder, owner: who.publicKey, lpPortfolio: v.rc.lp, shares });
  const exec = (v: VT, holder: PublicKey, who: Keypair, tok: PublicKey) => ltv.execRedeem(LP_ID, { ...outOf(v, tok), holder, owner: who.publicKey });
  const mkTaker = async (cap: bigint) => {
    const kp = Keypair.generate(); const tok = await tokFor(kp.publicKey, cap); const p = await newAcct(P, PORTFOLIO_SIZE);
    await send([p.ix, initPortfolio(P, { dex: DEX, portfolio: p.kp.publicKey, owner: kp.publicKey }), depositCollateral(P, V, { portfolio: p.kp.publicKey, depositor: kp.publicKey, sourceToken: tok, amount: cap })], [p.kp, kp]);
    return { kp, pfl: p.kp.publicKey, tok };
  };
  type TK = Awaited<ReturnType<typeof mkTaker>>;
  const p2p = (M: RM, a: TK, b: TK, mode: number, qty: bigint) => coreTrade(P, { dex: DEX, market: M.market, longPortfolio: a.pfl, longOwner: a.kp.publicKey, shortPortfolio: b.pfl, shortOwner: b.kp.publicKey, mode, qty });
  const rcTrade = (v: VT, t: TK, buys: boolean, qty: bigint) => rc.trade(RP, { cfg: v.rc.cfg, percolator: P, dex: DEX, market: v.M.market, lpPortfolio: v.rc.lp, rcPda: v.rc.pda, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty });

  // ================= setup of every cooldown-dependent block before one shared wait
  // A (veto A): replay of the Attacker / checker scenario
  const MA = await mkRelayMarket(); const VA = await mkVault(MA);
  { const c = await cfgOf(VA); let pinned = true; try { assertVaultBound(c, { percolator: P, riskProgram: RP }); } catch { pinned = false; }
    check("P4.client-accepts-only-pinned-v2-cfg", pinned, `client assertVaultBound on the live cfg (version ${c.version}): ${pinned ? "accepted" : "REFUSED (v1 cfg: no on-chain pin)"}`); }
  await send([jrDep(VA, 2000n * U)], [creator]);
  const bobH = await srDep(VA, bob, bobTok, 1000n * U);
  const sb0 = parseShare(await acct(bobH));
  await send([req(VA, bobH, bob, sb0.shares)], [bob]);
  // B (veto B, third-party trigger): outsider makes the genesis senior deposit of 1,001 atoms and leaves
  const MC = await mkRelayMarket(); const VC = await mkVault(MC);
  await send([jrDep(VC, 600n * U)], [creator]);
  const eveH = await srDep(VC, eve, eveTok, 1001n);
  await send([req(VC, eveH, eve, parseShare(await acct(eveH)).shares)], [eve]);
  // mallory's hedged P2P pair above N while the LP is flat
  const mA = await mkTaker(5_000n * U), mB = await mkTaker(5_000n * U);
  const m0 = parseMarket(await acct(MA.market)); const v0 = await vOf(VA); const N0 = rc.nCap(v0, 30_000n, m0.markPrice); const q1 = N0 + 1n * U;
  await send([p2p(MA, mA, mB, TRADE_MODE.OPEN, q1)], [mA.kp, mB.kp]);
  { const f = await lpOf(VA); const m = parseMarket(await acct(MA.market));
    check("A0.setup-hedged-p2p-oi-above-N-lp-flat", f.legs.every((l) => l.sideName === "flat") && m.oiLong === q1 && m.oiShort === q1 && q1 > N0, `LP flat; market OI ${q1 / U} units long = short, all mallory's two own keys; N(V=${usd(v0)}) = ${N0 / U} units`); }
  const tReq = (await slotNow()) + 152n;

  // L (finding 3: LP side bound) — mallory opens P2P, then hands one leg to the RC LP
  const ML = await mkRelayMarket(); const VL = await mkVault(ML);
  await send([jrDep(VL, 1000n * U)], [creator]); await srDep(VL, carol, carolTok, 1000n * U);
  const lA = await mkTaker(8_000n * U), lB = await mkTaker(8_000n * U);
  { const vL = await vOf(VL); const mL = parseMarket(await acct(ML.market)); const NL = rc.nCap(vL, 30_000n, mL.markPrice); const qL = NL + 3n * U; // above N, inside Core's own 3.33x IM
    await send([p2p(ML, lA, lB, TRADE_MODE.OPEN, qL)], [lA.kp, lB.kp]);
    await expectFail("L1.p2p-hand-off-into-lp-beyond-N-refused", [refreshLeg(P, { dex: DEX, market: ML.market, portfolio: lB.pfl }), rcTrade(VL, lB, true, qL)], [lB.kp], RERR.lpCapacity,
      `lB closes her ${qL / U}-unit P2P short by buying from the RC LP: |LP| would be ${qL / U} > N(${usd(vL)}) = ${NL / U} units (repeatable: the seniors' risk would have no bound)`);
    const f = await lpOf(VL);
    // RC v2 (council lean-ltv-r2 #3): a P2P hand-off may not GROW the LP's worst-case exposure W, even within N (spec §2.2 op 4); v1.1 admitted it
    // within N and this row said "lands". The LP is flat here, so a hand-off of NL/2 units would take W from 0 to NL/2.
    await expectFail("L3.hand-off-that-grows-W-refused-on-rc-v2", [refreshLeg(P, { dex: DEX, market: ML.market, portfolio: lB.pfl }), ...(f.legs.some((l) => l.sideName !== "flat") ? [refreshLp(VL)] : []), rcTrade(VL, lB, true, NL / 2n)], [lB.kp], RERR.lpCapacity,
      `lB hands ${NL / 2n / U} units (≤ N) to the flat LP: refused (W would grow from 0 by a P2P fill; the LP only takes exposure through RC opens)`);
  }

  // F (finding 6: post-oracle freshness + oracle age), I (finding 8: IM cushion): LP open against dave
  const MF = await mkRelayMarket(); const VF = await mkVault(MF);
  await send([jrDep(VF, 1500n * U)], [creator]); await srDep(VF, carol, carolTok, 1000n * U);
  const dT = await mkTaker(5_000n * U);
  await send([rcTrade(VF, dT, true, 20n * U)], [dT.kp]);
  { // same-slot pre-oracle: refresh the LP leg, THEN the relay cranks the price in the same transaction, then a deposit prices V
    const m = parseMarket(await acct(MF.market)); await writeSource(MF.src, m.markPrice + m.markPrice / 100n);
    const d = await srIx(VF, bob, bobTok, 10n * U);
    await expectFail("F1.same-slot-pre-oracle-deposit-refused", [refreshLp(VF), crankIx(MF), ...d.ixs], d.signers, 122,
      "one tx: RefreshLeg(LP) -> FeedRelay Crank (+1%) -> DepositSenior: V is the pre-oracle value; v2 runs Core's post-oracle check (stalePortfolioLeg)");
    await waitSlots(2n); await writeSource(MF.src, m.markPrice + m.markPrice / 100n);
    const d2 = await srIx(VF, bob, bobTok, 10n * U);
    await expectLand("F2.post-oracle-deposit-lands", [crankIx(MF), refreshLp(VF), ...d2.ixs], d2.signers, "one tx: Crank -> RefreshLeg(LP) -> DepositSenior (V is post-oracle)");
  }
  { // IM cushion while the LP is open: leaving v1's floor/minimum is refused, floor + Core IM lands
    await waitSlots(2n); await send([refreshLp(VF)], []);
    const c = await cfgOf(VF); const f = await lpOf(VF); const v = f.capital + f.totalLockedMm; const j = juniorVal(v, c.seniorClaim);
    const v1Floor = floorReq(c.seniorClaim, c.floorBps); const left1 = v1Floor > c.minJunior ? v1Floor : c.minJunior;
    const v2Need = floorReq(liveClaim(c.seniorClaim, c.shares), c.floorBps) + f.totalIm;
    await expectFail("I1.junior-exit-to-floor-with-open-lp-refused", [refreshLp(VF), jrWd(VF, j - left1)], [creator], LERR.juniorCover,
      `LP short 20 units, Core IM ${usd(f.totalIm)}: leaving ${usd(left1)} (v1's floor ${usd(v1Floor)} / $500 minimum) would let a loss the smoothed mark has not booked fall on the seniors; v2 keeps floor + IM = ${usd(v2Need)}`);
    await waitSlots(1n);
    const f2 = await lpOf(VF); const c2 = await cfgOf(VF); const j2 = juniorVal(f2.capital + f2.totalLockedMm, c2.seniorClaim);
    const need2 = floorReq(liveClaim(c2.seniorClaim, c2.shares), c2.floorBps) + f2.totalIm;
    const a2 = j2 > need2 + 10n * U && need2 + 10n * U >= c2.minJunior ? j2 - need2 - 10n * U : 1n;
    await expectLand("I2.junior-exit-keeping-floor-plus-im-lands", [refreshLp(VF), jrWd(VF, a2)], [creator], `withdraw ${usd(a2)} leaving floor + IM (${usd(need2)}) + $10`);
  }
  // stale oracle with an open LP (short maxStaleness market)
  const MS = await mkRelayMarket({ maxStaleness: 40n }); const VS = await mkVault(MS);
  await send([jrDep(VS, 1500n * U)], [creator]); await srDep(VS, carol, carolTok, 1000n * U);
  const sT = await mkTaker(5_000n * U);
  await writeSource(MS.src, params.initPrice); await send([crankIx(MS)], []);
  await send([rcTrade(VS, sT, true, 10n * U)], [sT.kp]);
  const tStale = (BigInt(parseMarket(await acct(MS.market)).lastOracleSlot)) + 45n;

  // N (finding 7: RC nCap overflow): low-price market, $100M junior
  const MN = await mkRelayMarket({ initPrice: 10n }); const VN = await mkVault(MN);
  const bigJr = 100_000_000n * U;
  await send([jrDep(VN, bigJr)], [creator]);
  { const m = parseMarket(await acct(MN.market)); const raw = (((await vOf(VN)) * 30_000n) / 10_000n) * 1_000_000n / m.markPrice;
    await expectLand("N1.junior-exit-on-low-price-huge-lp-lands", [jrWd(VN, 1n * U)], [creator], `mark ${m.markPrice} (E6), V ${usd(await vOf(VN))}: λ·C·1e6/P = ${raw} ${raw >= 1n << 64n ? "≥" : "<"} 2^64 (v1 RC reverted every LpWithdraw here)`); }

  // ================= after the cooldown
  await waitUntil(tReq);
  await expectLand("A3.senior-exit-lands-despite-p2p-oi", [exec(VA, bobH, bob, bobTok)], [bob], `cooldown elapsed, LP flat, V ${usd(await vOf(VA))} ≥ C: bob's ExecRedeem with mallory's ${q1 / U}-unit hedged pair open`);
  const aJr = await expectLand("A4.junior-exit-lands-despite-p2p-oi", [jrWd(VA, 1n * U)], [creator], "creator WithdrawJunior $1 of $2000 with mallory's pair open");
  void aJr;
  { const N1 = rc.nCap(await vOf(VA), 30_000n, m0.markPrice); const q2 = N1 + 1n * U > q1 ? N1 + 1n * U - q1 : 1n * U;
    await send([p2p(MA, mA, mB, TRADE_MODE.OPEN, q2)], [mA.kp, mB.kp]); // the attacker's top-up step
    await expectLand("A5.junior-exit-lands-after-attacker-top-up", [jrWd(VA, 1n * U)], [creator], `mallory tops up to ${(q1 + q2) / U} units > N: the creator's $1 still lands`);
    await send([p2p(MA, mA, mB, TRADE_MODE.CLOSE, q1 + q2)], [mA.kp, mB.kp]); }
  { const sb = parseShare(await acct(bobH)); if (sb.reqShares > 0n) await trySend([exec(VA, bobH, bob, bobTok)], [bob]); } // v1: exits only after the unwind

  // ================= B (veto B): wind-down of the senior side, then the creator's full exit
  { const c = await cfgOf(VA); const v = await vOf(VA); const sb = parseShare(await acct(bobH));
    check("B0.no-live-seniors", c.seniorClaim === DEAD_SHARES && c.shares === DEAD_SHARES && sb.shares === 0n && sb.reqShares === 0n, `vault A: C=${c.seniorClaim} S=${c.shares} (dead shares only), V ${usd(v)}`);
    const j = juniorVal(v, c.seniorClaim);
    await expectLand("B1.full-junior-exit-lands", [jrWd(VA, j)], [creator], `creator withdraws the WHOLE junior ${usd(j)} (v1: residual 0 < floor(C=1000) refused 1047, last $500 locked for ever)`);
    const c2 = await cfgOf(VA); const v2 = await vOf(VA);
    check("B2.only-dead-claim-left", v2 === DEAD_SHARES && c2.seniorClaim === DEAD_SHARES && c2.shares === DEAD_SHARES && c2.juniorNet === 0n, `vault A after: V ${v2} atoms = dead claim, C=S=${c2.seniorClaim}, juniorNet ${c2.juniorNet}`);
    await expectLand("B3.vault-reusable-after-full-exit", [jrDep(VA, 500n * U)], [creator], "creator re-seeds the junior with $500");
    const d = await srIx(VA, carol, carolTok, 100n * U);
    await expectLand("B3b.senior-deposit-after-reseed", d.ixs, d.signers, "carol deposits $100 senior into the re-seeded vault");
  }
  await expectLand("B4.outsider-redeems-her-genesis-share", [exec(VC, eveH, eve, eveTok)], [eve], "vault C: eve redeems her 1 share");
  { const c = await cfgOf(VC); const j = juniorVal(await vOf(VC), c.seniorClaim);
    await expectLand("B5.full-junior-exit-after-outsider-genesis-lands", [jrWd(VC, j)], [creator], `vault C (C=S=${c.seniorClaim}): creator withdraws the whole junior ${usd(j)} (v1: 1047, an outsider's 1,001 atoms locked $500 for ever)`); }

  // ================= F3/F4: stale oracle with an open LP
  await waitUntil(tStale);
  { const d = await srIx(VS, bob, bobTok, 10n * U);
    await expectFail("F3.stale-oracle-deposit-refused", [refreshLp(VS), ...d.ixs], d.signers, 106, "LP open, mark older than maxStaleness 40: a senior deposit would be priced on an old mark (Core oracleStale)");
    await expectFail("F4.stale-oracle-junior-exit-refused", [refreshLp(VS), jrWd(VS, 1n * U)], [creator], 106, "LP open, stale mark: the junior (the insider) may not exit on an old price"); }

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ ltv: LP_ID.toBase58(), risk: RP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLTV FINDINGS E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV FINDINGS E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
