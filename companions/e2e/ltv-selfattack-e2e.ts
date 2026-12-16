/**
 * Self-attack (independent adversarial review of LTV v5, lane lean-ltv-fix3). Rows are OBSERVATIONS: "ok" = the observed behaviour
 * matches what the reviewer predicted from the code (an "ok" on an SA-BROKE row means the attack worked). Harness copied from
 * ltv-findings3-e2e.ts (same env). Rows:
 *   SA3a/b  A3: stale-mark haircut on a senior exit is kept by the junior; the creator later withdraws it as cash.
 *   SA3c-f  A3: anyone can flip the market to WINDDOWN once stale (permanent stale for the LTV); escape = permissionless ClearDeadLeg.
 *   SAPa-c  PROP: exit-lane boundary to the atom (Core headroom H: request H+1 refused by Core, request H lands and pays exactly H).
 *   SA1a-c  A1: after the last senior leaves, an outsider hedged pair keeps the creator's junior behind the records gate (1029).
 *   SA5a-c  A5/A6: dead-share residual (genesis 1001-atom senior, full junior exit, 1000 atoms stranded).
 *   SA4a    A4: lane root + an rcProg that is not the root's pin is refused.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction, AccountMeta } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, marketParamsProblem, startWindDown, clearDeadLeg } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { mockPythBytes, clusterClock, MOCK_PYTH } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import * as rc from "../client/ltv-rc3.js";
import { RC_CFG_SIZE, deriveRcPda, Dials, RERR } from "../client/ltv-rc3.js";
import * as ltv from "../client/ltv.js";
import { LERR, LTV_CFG_SIZE, SHARE_SIZE, ROOT_SIZE, deriveLtvPda, parseLtvCfg, parseShare, programDataOf, assertRelayPinned, exitLaneHeadroom, assertSeniorExitLane, payoutOf } from "../client/ltv.js";
import { RELAY_CFG_SIZE, SOURCE_PYTH_V2, initRelay, crank as relayCrank, deriveRelayPda, initRoot, registerSource, derivePushFeed } from "../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!), LP_ID = new PublicKey(process.env.LTV_ID!);
const FR = new PublicKey(process.env.FEEDRELAY_ID!), RCS = new PublicKey(process.env.RCSTOCK_ID!);
const LANE = process.env.LTV_EXIT_LANE === "1";
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const U = 1_000_000n;
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
const MOCK_PUSH = Keypair.generate().publicKey, relayRegistrar = Keypair.generate();
let nextShard = 1, relayRegCount = 0;

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
// A Core RefreshLeg on a portfolio with no active leg in that market answers 125 legNotFound (a flat LP has nothing to
// refresh). Such refreshes are tagged by the suite (lpRefresh) and dropped here when the LP is flat at send time.
const LP_REFRESH = new WeakMap<TransactionInstruction, { portfolio: PublicKey; market: PublicKey }>();
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  const kept: TransactionInstruction[] = [];
  for (const ix of ixs) { const t = LP_REFRESH.get(ix);
    if (t) { const f = parsePortfolio(await acct(t.portfolio)); if (!f.legs.some((l: any) => l.market.equals(t.market))) continue; }
    kept.push(ix); }
  return sendAndConfirmTransaction(conn, new Transaction().add(...kept), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
const errCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number | null, why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected error ${code ?? "(builtin)"}`); return false; }
  catch (e: any) { const got = errCode(e); check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + errText(e).replace(/\s+/g, " ").slice(0, 140)} (want ${code ?? "a builtin error"})`); return true; }
}
async function expectLand(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string) {
  try { const sig = await send(ixs, signers); check(id, true, `${why}: landed`); return sig; }
  catch (e: any) { const got = errCode(e); check(id, false, `${why}: REFUSED ${got !== null ? "with " + got + " " : ""}${errText(e).replace(/\s+/g, " ").slice(0, 220)}`); return null; }
}
const code = async (ixs: TransactionInstruction[], signers: Keypair[]) => { try { await send(ixs, signers); return "LANDED"; } catch (e: any) { return String(errCode(e) ?? errText(e).replace(/\s+/g, " ").slice(0, 160)); } };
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
async function waitUntil(slot: bigint) { while ((await slotNow()) < slot) await new Promise((r) => setTimeout(r, 300)); }
const usd = (x: bigint) => `${x < 0n ? "-" : ""}${(x < 0n ? -x : x) / U}.${String((x < 0n ? -x : x) % U).padStart(6, "0").slice(0, 2)}`;
async function writeSource(src: PublicKey, priceE6: bigint, owner: PublicKey = MOCK_PYTH) {
  const { slot, unixTs } = await clusterClock(conn);
  const data = mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n });
  const pad = Buffer.concat([data, Buffer.alloc(Math.max(0, 134 - data.length))]);
  await setAcctRaw(src, pad, owner, 2_000_000);
}
async function setAcctRaw(k: PublicKey, data: Buffer, owner: PublicKey, lamports?: number) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [k.toBase58(), { lamports: lamports ?? Number(await rentFor(data.length)), data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
async function txLogs(sig: string) {
  for (let i = 0; i < 20; i++) { const t = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }); if (t?.meta?.logMessages) return t.meta.logMessages; await new Promise((r) => setTimeout(r, 300)); }
  return [] as string[];
}

async function main() {
  console.log(`ltv self-attack e2e: RPC ${RPC} core ${P.toBase58()} risk ${RP.toBase58()} (exit lane declared: ${LANE}) rcstock ${RCS.toBase58()} ltv ${LP_ID.toBase58()} relay ${FR.toBase58()}`);
  {
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const want = LEAN_CODE.percolator; const sha = crypto.createHash("sha256").update(pdd.subarray(45, 45 + want.len)).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core sha256 ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (d8dee78)`);
    for (const [nm, id, so] of [["risk", RP, process.env.RISK_SO!], ["ltv", LP_ID, process.env.LTV_SO!], ["feedrelay", FR, process.env.FEED_RELAY_SO!]] as const) {
      const p = await acct(id); const pd = await acct(new PublicKey(p.subarray(4, 36))); const local = fs.readFileSync(so);
      const h = crypto.createHash("sha256").update(pd.subarray(45, 45 + local.length)).digest("hex");
      console.log(`     ${nm} ELF on chain sha256 ${h} (${local.length} B)`);
    }
  }
  await conservation("C1.conservation-start");

  const [creator, bob, carol, dave, oracle, riskAuth, riskKey, feeSink] = Array.from({ length: 8 }, () => Keypair.generate());
  const tokFor = async (owner: PublicKey, amt = 0n) => { await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: owner, lamports: 20_000_000 })], []); const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const creatorTok = await tokFor(creator.publicKey, 200_000_000n * U), bobTok = await tokFor(bob.publicKey, 20_000n * U), carolTok = await tokFor(carol.publicKey, 20_000n * U);
  const daveTok = await tokFor(dave.publicKey, 20_000n * U);

  const params = { initPrice: 100_000_000n, imBps: 3000n, mmBps: 1500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 150n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: feeSink.publicKey };
  const prob = marketParamsProblem(params as any); if (prob) throw new Error(`market params: ${prob}`);
  await send([initRoot(FR, { authority: funder.publicKey, registrar: relayRegistrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })], []);
  type RM = { market: PublicKey; relayCfg: PublicKey; src: PublicKey; pda: PublicKey };
  const mkRelayMarket = async (o: { maxStaleness?: bigint } = {}): Promise<RM> => {
    const rcfg = await newAcct(FR, RELAY_CFG_SIZE), m = await newAcct(P, MARKET_SIZE);
    const shard = nextShard++; const [srcKey, srcBump] = derivePushFeed(MOCK_PUSH, shard, FEED_ID);
    const [pda, bump] = deriveRelayPda(FR, rcfg.kp.publicKey); const px = params.initPrice;
    await writeSource(srcKey, px);
    const rootIdx = relayRegCount; await send([registerSource(FR, { registrar: relayRegistrar.publicKey, source: srcKey, sourceType: SOURCE_PYTH_V2, shard, bump: srcBump })], [relayRegistrar]); relayRegCount++;
    await send([rcfg.ix, m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: pda, params: { ...params, initPrice: px, maxStaleness: o.maxStaleness ?? params.maxStaleness } }),
      initRelay(FR, { cfg: rcfg.kp.publicKey, percolator: P, source: srcKey, guardian: oracle.publicKey, feedOrMarket: m.kp.publicKey,
        params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: 60n, maxConfBps: 50n, feedId: FEED_ID, pdaBump: bump, ewmaAlphaBps: 5000n, ewmaMaxDevBps: 500n, multBps: 0n, minFundDt: 1n, rootIdx } })], [rcfg.kp, m.kp]);
    return { market: m.kp.publicKey, relayCfg: rcfg.kp.publicKey, src: srcKey, pda };
  };
  const crankIx = (M: RM) => relayCrank(FR, { cfg: M.relayCfg, market: M.market, source: M.src, relayPda: M.pda, percolator: P });
  const dials = (lpAuth: PublicKey): Dials => ({
    lambdaBps: 30_000n, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: 300n,
    thr: [1_000_000_000n, 10_000_000_000n, 100_000_000_000n], lev: [300n, 320n, 333n], epochSlots: 9_000n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1, riskAuth: riskAuth.publicKey, lpAuth, riskKey: riskKey.publicKey });
  type RCX = { cfg: PublicKey; lp: PublicKey; pda: PublicKey; prog: PublicKey };
  const mkRc = async (market: PublicKey, lpAuth: PublicKey, rcProg: PublicKey): Promise<RCX> => {
    const cfg = await newAcct(rcProg, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [pda, bump] = deriveRcPda(rcProg, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(rcProg, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: pda, bump, dials: dials(lpAuth) })], [cfg.kp, lp.kp]);
    return { cfg: cfg.kp.publicKey, lp: lp.kp.publicKey, pda, prog: rcProg };
  };

  // ================= roots (upgrade authority = funder): "lane" pins RISK_ID with exitLane = LTV_EXIT_LANE, "stock" pins stock RC v3 with exitLane = 0
  const ROOT_SZ = process.env.LTV_ROOT_SIZE ? Number(process.env.LTV_ROOT_SIZE) : ROOT_SIZE; // 304 = reviewed v3 ELF, 312 = v5
  const DEC = Keypair.generate().publicKey, DEC2 = Keypair.generate().publicKey, DEC3 = Keypair.generate().publicKey;
  const mkRoot = async (o: { rcProg: PublicKey; lane: boolean | number; owners?: PublicKey[] }) => {
    const r = await newAcct(LP_ID, ROOT_SZ);
    const ix = ltv.initRoot(LP_ID, { root: r.kp.publicKey, authority: funder.publicKey, programData: programDataOf(LP_ID), percolator: P, riskProgram: o.rcProg, feedRelay: FR,
      oracleGuardian: oracle.publicKey, dialAuth: riskAuth.publicKey, feedOwners: o.owners ?? [DEC, MOCK_PYTH], ...(typeof o.lane === "number" ? { exitLaneByte: o.lane } : { exitLane: o.lane }) });
    return { k: r.kp.publicKey, ixs: [r.ix, ix], kp: r.kp };
  };
  const rLane = await mkRoot({ rcProg: RP, lane: LANE }); await send(rLane.ixs, [rLane.kp]); const ROOT_LANE = rLane.k;
  const rStock = await mkRoot({ rcProg: RCS, lane: false }); await send(rStock.ixs, [rStock.kp]); const ROOT_STOCK = rStock.k;
  { let ok = false, d = "";
    try { const a = ltv.parseRoot(await acct(ROOT_LANE)), b = ltv.parseRoot(await acct(ROOT_STOCK)); ok = a.version === 3 && a.exitLane === LANE && b.exitLane === false; d = `lane root v${a.version} exitLane=${a.exitLane}, stock root exitLane=${b.exitLane}`; }
    catch (e: any) { d = `no v5 root layout (${String(e.message).slice(0, 60)})`; }
    check("K0.root-v5-books-exit-lane", ok, d); }
  type VT = { cfg: PublicKey; pda: PublicKey; rc: RCX; M: RM; root: PublicKey };
  const initIx = (M: RM, rcx: RCX, c: PublicKey, pda: PublicKey, bump: number, root: PublicKey, allowOutside: boolean, relayCfg?: PublicKey) =>
    ltv.initVault(LP_ID, { cfg: c, payer: funder.publicKey, percolator: P, dex: DEX, market: M.market, lpPortfolio: rcx.lp, riskProgram: rcx.prog, riskCfg: rcx.cfg, ltvPda: pda, bump,
      allowOutside, cooldown: 150n, floorBps: 2000n, minJunior: 500n * U, juniorOwner: creator.publicKey, root, relayCfg: relayCfg ?? M.relayCfg });
  const mkVault = async (M: RM, o: { root?: PublicKey; rcProg?: PublicKey; allowOutside?: boolean } = {}): Promise<VT> => {
    const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey);
    const root = o.root ?? ROOT_LANE; const rcx = await mkRc(M.market, pda, o.rcProg ?? RP);
    await send([c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, root, o.allowOutside ?? true)], [c.kp]);
    return { cfg: c.kp.publicKey, pda, rc: rcx, M, root };
  };
  const coreOf = (v: VT) => ({ percolator: P, dex: DEX, lpPortfolio: v.rc.lp, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID });
  const outOf = (v: VT, destTok: PublicKey) => ({ ...coreOf(v), cfg: v.cfg, ltvPda: v.pda, riskProgram: v.rc.prog, riskCfg: v.rc.cfg, rcPda: v.rc.pda, market: v.M.market, destTok });
  const lpOf = async (v: VT) => parsePortfolio(await acct(v.rc.lp));
  const vOf = async (v: VT) => { const f = await lpOf(v); return f.capital + f.totalLockedMm; };
  const cfgOf = async (v: VT) => parseLtvCfg(await acct(v.cfg));
  const jrDep = (v: VT, amount: bigint) => ltv.depositJunior(LP_ID, { ...coreOf(v), cfg: v.cfg, juniorOwner: creator.publicKey, tok: creatorTok, amount });
  const jrWd = (v: VT, amount: bigint, rcExtras?: AccountMeta[]) => ltv.withdrawJunior(LP_ID, { ...outOf(v, creatorTok), juniorOwner: creator.publicKey, amount, rcExtras });
  const refreshLp = (v: VT) => { const ix = refreshLeg(P, { dex: DEX, market: v.M.market, portfolio: v.rc.lp }); LP_REFRESH.set(ix, { portfolio: v.rc.lp, market: v.M.market }); return ix; };
  const srDep = async (v: VT, who: Keypair, tok: PublicKey, amount: bigint) => {
    const h = await newAcct(LP_ID, SHARE_SIZE);
    await send([h.ix, ltv.depositSenior(LP_ID, { ...coreOf(v), cfg: v.cfg, holder: h.kp.publicKey, holderSigns: true, depositor: who.publicKey, depositorTok: tok, amount, market: v.M.market })], [who, h.kp]);
    return h.kp.publicKey;
  };
  const req = (v: VT, holder: PublicKey, who: Keypair, shares: bigint) => ltv.requestRedeem(LP_ID, { cfg: v.cfg, holder, owner: who.publicKey, lpPortfolio: v.rc.lp, shares });
  const exec = (v: VT, holder: PublicKey, who: Keypair, tok: PublicKey, rcExtras?: AccountMeta[]) => ltv.execRedeem(LP_ID, { ...outOf(v, tok), holder, owner: who.publicKey, rcExtras });
  const mkTaker = async (cap: bigint) => {
    const kp = Keypair.generate(); const tok = await tokFor(kp.publicKey, cap); const p = await newAcct(P, PORTFOLIO_SIZE);
    await send([p.ix, initPortfolio(P, { dex: DEX, portfolio: p.kp.publicKey, owner: kp.publicKey }), depositCollateral(P, V, { portfolio: p.kp.publicKey, depositor: kp.publicKey, sourceToken: tok, amount: cap })], [p.kp, kp]);
    return { kp, pfl: p.kp.publicKey, tok };
  };
  type TK = Awaited<ReturnType<typeof mkTaker>>;
  const rcTrade = (v: VT, t: TK, buys: boolean, qty: bigint) => rc.trade(v.rc.prog, { cfg: v.rc.cfg, percolator: P, dex: DEX, market: v.M.market, lpPortfolio: v.rc.lp, rcPda: v.rc.pda, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty });
  const rcCounters = async (v: VT) => { const b = await acct(v.rc.cfg); return { rcL: b.readBigUInt64LE(440), rcS: b.readBigUInt64LE(448) }; };
  const lpV = (f: any) => f.capital + f.totalLockedMm;
  const jv = async (v: VT) => { const f = await lpOf(v); const V0 = lpV(f); const c = (await cfgOf(v)).seniorClaim; return V0 - (V0 < c ? V0 : c); };
  const [erin, frank] = [Keypair.generate(), Keypair.generate()];
  const erinTok = await tokFor(erin.publicKey, 20_000n * U), frankTok = await tokFor(frank.publicKey, 10n * U);
  let lastReq = 0n; const noteReq = async () => { lastReq = (await slotNow()) + 152n; };

  // ---- A4 (setup-time): a lane root + an RC program that is not the root's pin
  { const M = await mkRelayMarket(); const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M.market, pda, RCS);
    await expectFail("SA4a.lane-root-with-unpinned-rc-refused", [c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, ROOT_LANE, true)], [c.kp], LERR.progMismatch,
      "InitVault (allowOutside) on the exit-lane root with rcProg = stock RC v3 (not the root's rcProg): would let gate 1 reach an RC without the lane"); }

  // ---- A3 setup S: stale-mark haircut (maxStaleness 40), junior 600 < LP IM 900
  const MS = await mkRelayMarket({ maxStaleness: 40n }); const VS = await mkVault(MS);
  await send([jrDep(VS, 600n * U)], [creator]);
  const bobS = await srDep(VS, bob, bobTok, 200n * U); await srDep(VS, dave, daveTok, 800n * U);
  const tS = await mkTaker(10_000n * U);
  await writeSource(MS.src, params.initPrice); await send([crankIx(MS)], []);
  const openS = await code([refreshLp(VS), rcTrade(VS, tS, true, 30n * U)], [tS.kp]);
  await send([req(VS, bobS, bob, parseShare(await acct(bobS)).shares)], [bob]); await noteReq();

  // ---- A3 setup W: same shape, used for permissionless StartWindDown + escape
  const MW = await mkRelayMarket({ maxStaleness: 40n }); const VW = await mkVault(MW);
  await send([jrDep(VW, 600n * U)], [creator]);
  const carolW = await srDep(VW, carol, carolTok, 200n * U); await srDep(VW, erin, erinTok, 800n * U);
  const tW = await mkTaker(10_000n * U);
  await writeSource(MW.src, params.initPrice); await send([crankIx(MW)], []);
  const openW = await code([refreshLp(VW), rcTrade(VW, tW, true, 30n * U)], [tW.kp]);
  await send([req(VW, carolW, carol, parseShare(await acct(carolW)).shares)], [carol]); await noteReq();

  // ---- PROP setup R: exact Core headroom; junior 600, dave 800 + erin 800 (par: C == S, pay == shares), taker 50 units
  const MR = await mkRelayMarket(); const VR = await mkVault(MR);
  await send([jrDep(VR, 600n * U)], [creator]);
  const daveR = await srDep(VR, dave, daveTok, 800n * U), erinR = await srDep(VR, erin, erinTok, 800n * U);
  const tR = await mkTaker(10_000n * U);
  await writeSource(MR.src, params.initPrice); await send([crankIx(MR)], []);
  const openR = await code([refreshLp(VR), rcTrade(VR, tR, true, 50n * U)], [tR.kp]);
  await send([refreshLp(VR)], []);
  const fR0 = await lpOf(VR); const hr0 = exitLaneHeadroom(fR0); const cR0 = await cfgOf(VR);
  check("SAP0.setup", openR === "LANDED" && cR0.seniorClaim === cR0.shares && hr0 + 1n <= 800n * U - 1000n && hr0 > 0n,
    `taker 50 units: ${openR}; V ${usd(lpV(fR0))} IM ${usd(fR0.totalIm)} cap ${usd(fR0.capital)} -> Core headroom ${hr0} atoms; C ${cR0.seniorClaim} == S ${cR0.shares}`);
  const okR = openR === "LANDED" && hr0 + 1n <= 800n * U - 1000n && hr0 > 0n;
  if (okR) { await send([req(VR, daveR, dave, hr0 + 1n), req(VR, erinR, erin, hr0)], [dave, erin]); await noteReq(); }

  // ---- A1 setup X: hedged pair W = N, LP flat; bob is the only senior
  const MX = await mkRelayMarket(); const VX = await mkVault(MX);
  await send([jrDep(VX, 2000n * U)], [creator]);
  const bobX = await srDep(VX, bob, bobTok, 1000n * U);
  await send([req(VX, bobX, bob, parseShare(await acct(bobX)).shares)], [bob]); await noteReq();
  const mA = await mkTaker(10_000n * U), mB = await mkTaker(10_000n * U);
  const N0 = rc.nCap(await vOf(VX), 30_000n, parseMarket(await acct(MX.market)).markPrice);
  const rA = await code([rcTrade(VX, mA, true, N0)], [mA.kp]); const rB = await code([refreshLp(VX), rcTrade(VX, mB, false, N0)], [mB.kp]);
  check("SA1.setup-hedged-pair", rA === "LANDED" && rB === "LANDED" && (await lpOf(VX)).legs.every((l: any) => l.sideName === "flat"), `mallory A/B ${N0 / U} units each: ${rA} / ${rB}, LP flat`);

  // ---- A5 setup D: genesis senior of 1001 atoms (1 live share)
  const MD = await mkRelayMarket(); const VD = await mkVault(MD);
  await send([jrDep(VD, 600n * U)], [creator]);
  const frankD = await srDep(VD, frank, frankTok, 1001n);
  { const h = parseShare(await acct(frankD)); const c = await cfgOf(VD);
    check("SA5.setup", h.shares === 1n && c.shares === 1001n && c.seniorClaim === 1001n, `frank 1001 atoms -> ${h.shares} share; C ${c.seniorClaim} S ${c.shares}`); }
  await send([req(VD, frankD, frank, 1n)], [frank]); await noteReq();

  await waitUntil(lastReq);

  // ================= A3: stale haircut, who keeps it
  { await send([refreshLp(VS)], []);
    const f = await lpOf(VS); const v = lpV(f); const c0 = await cfgOf(VS); const h = parseShare(await acct(bobS));
    const age = (await slotNow()) - BigInt(parseMarket(await acct(MS.market)).lastOracleSlot);
    const j0 = v - (v < c0.seniorClaim ? v : c0.seniorClaim);
    const t0 = await tokBal(bobTok); const r = await code([refreshLp(VS), exec(VS, bobS, bob, bobTok)], [bob]); const paid = (await tokBal(bobTok)) - t0;
    const c1 = await cfgOf(VS); const v1 = lpV(await lpOf(VS)); const j1 = v1 - (v1 < c1.seniorClaim ? v1 : c1.seniorClaim);
    const claimRed = c0.seniorClaim - c1.seniorClaim; const hc = claimRed - paid;
    check("SA3a.BROKE.stale-haircut-kept-by-junior", openS === "LANDED" && r === "LANDED" && hc > 0n && j1 - j0 === hc,
      `oracle age ${age} > 40, LP open (IM ${usd(f.totalIm)}, V ${usd(v)}, C ${usd(c0.seniorClaim)}, junior ${usd(j0)}): bob's ExecRedeem ${r}: request ${usd(h.reqValue)}, paid ${usd(paid)}, claim burned ${usd(claimRed)} -> haircut ${usd(hc)} (${hc} atoms); junior ${usd(j0)} -> ${usd(j1)} (+${j1 - j0} atoms)`);
    // no loss ever materialises: the mark comes back unchanged, the taker closes, the creator cashes the haircut
    await writeSource(MS.src, params.initPrice); const rc1 = await code([crankIx(MS)], []);
    const rcl = await code([refreshLp(VS), refreshLeg(P, { dex: DEX, market: MS.market, portfolio: tS.pfl }), rcTrade(VS, tS, false, 30n * U)], [tS.kp]);
    const j2 = await jv(VS); const c2 = await cfgOf(VS); const preCap = j0 > 500n * U ? j0 - 500n * U : 0n; const a = j2 > 500n * U ? j2 - 500n * U : 1n;
    const rw = await code([refreshLp(VS), jrWd(VS, a)], [creator]);
    check("SA3b.BROKE.creator-cashes-the-haircut", rw === "LANDED" && a > preCap && a - preCap >= hc,
      `fresh crank ${rc1}; taker closes at the same mark ${rcl} (LP flat, no loss booked); creator WithdrawJunior ${usd(a)} (junior ${usd(j2)} - minJunior 500; dave's C ${usd(c2.seniorClaim)}): ${rw}; before bob's exit the creator could take at most ${usd(preCap)}; extra ${usd(a - preCap)} vs haircut ${usd(hc)}`); }

  // ================= A3: permissionless StartWindDown makes the LTV's stale branch permanent; escape via ClearDeadLeg
  { const m0 = parseMarket(await acct(MW.market)); const age = (await slotNow()) - BigInt(m0.lastOracleSlot);
    const rw = await code([startWindDown(P, { market: MW.market })], []); const st1 = parseMarket(await acct(MW.market)).status;
    check("SA3c.anyone-winds-down-the-stale-market", openW === "LANDED" && rw === "LANDED" && st1 === 1, `oracle age ${age} > 40: StartWindDown sent by an unrelated fee payer: ${rw}; market status ${st1}`);
    await writeSource(MW.src, params.initPrice); const rcr = await code([crankIx(MW)], []); const st2 = parseMarket(await acct(MW.market)).status;
    const m2 = parseMarket(await acct(MW.market)); const age2 = (await slotNow()) - BigInt(m2.lastOracleSlot);
    check("SA3d.winddown-is-permanent", st2 === 1, `fresh relay crank after: ${rcr}; status ${st2}, oracle age ${age2}: markStale() is true for every later exit while the LP is open`);
    await send([refreshLp(VW)], []);
    const f = await lpOf(VW); const v = lpV(f); const c = await cfgOf(VW); const h = parseShare(await acct(carolW));
    const naive = (() => { const w2 = payoutOf(h.reqShares, v - (v < f.totalIm ? v : f.totalIm), c.seniorClaim, c.shares); return w2 < h.reqValue ? w2 : h.reqValue; })();
    const rcl = await code([clearDeadLeg(P, { dex: DEX, market: MW.market, portfolio: VW.rc.lp })], []);
    const f2 = await lpOf(VW);
    const flat = f2.legs.every((l: any) => l.sideName === "flat");
    check("SA3e.escape-cleardeadleg-flattens-the-lp", rcl === "LANDED" && flat, `permissionless ClearDeadLeg on the LP in WINDDOWN: ${rcl}; LP flat ${flat}; V ${usd(v)} -> ${usd(lpV(f2))}, IM ${usd(f.totalIm)} -> ${usd(f2.totalIm)}`);
    const t0 = await tokBal(carolTok); const r = await code([refreshLp(VW), exec(VW, carolW, carol, carolTok)], [carol]); const paid = (await tokBal(carolTok)) - t0;
    check("SA3f.exit-after-escape-pays-the-request", r === "LANDED" && paid === h.reqValue, `carol ExecRedeem after the clear: ${r}, paid ${usd(paid)} (request ${usd(h.reqValue)}; without the clear the LTV would pay ${usd(naive)})`); }

  // ================= PROP: Core boundary to the atom
  if (okR) { await send([refreshLp(VR)], []); const f = await lpOf(VR); const hr1 = exitLaneHeadroom(f);
    const hd = parseShare(await acct(daveR)), he = parseShare(await acct(erinR));
    const rd = await code([refreshLp(VR), exec(VR, daveR, dave, daveTok)], [dave]);
    check("SAPa.headroom-plus-1-refused-by-core", hd.reqValue === hr0 + 1n && rd === "107", `headroom at exec ${hr1} (at request ${hr0}); dave requests ${hd.reqValue} atoms: ${rd} (want 107 Core insufficientMargin)`);
    const t0 = await tokBal(erinTok); const re = await code([refreshLp(VR), exec(VR, erinR, erin, erinTok)], [erin]); const paid = (await tokBal(erinTok)) - t0;
    const f2 = await lpOf(VR);
    check("SAPb.headroom-exact-lands-to-the-atom", re === "LANDED" && paid === he.reqValue && he.reqValue === hr1, `erin requests ${he.reqValue} atoms (= headroom ${hr1}): ${re}, paid ${paid} atoms; after: cap ${f2.capital} + lk ${f2.totalLockedMm} - IM ${f2.totalIm} = ${lpV(f2) - f2.totalIm}`);
    const rj = await code([refreshLp(VR), jrWd(VR, 1n * U)], [creator]);
    check("SAPc.junior-frozen-while-dave-waits", rj === String(LERR.juniorCover), `creator WithdrawJunior $1 while dave is held: ${rj}`); }

  // ================= A1: outsider hedged pair vs the junior, no senior left
  let sA1 = 0n;
  { const h = parseShare(await acct(bobX)); const t0 = await tokBal(bobTok); const r = await code([refreshLp(VX), exec(VX, bobX, bob, bobTok)], [bob]); const paid = (await tokBal(bobTok)) - t0;
    check("SA1a.senior-exits-over-hedged-pair", r === "LANDED" && paid === h.reqValue, `bob ExecRedeem ${usd(h.reqValue)}: ${r}, paid ${usd(paid)}`);
    const c = await cfgOf(VX); const live = c.shares === 0n ? 0n : c.seniorClaim - (1000n * c.seniorClaim / c.shares < c.seniorClaim ? 1000n * c.seniorClaim / c.shares : c.seniorClaim);
    const j = await jv(VX); sA1 = await slotNow(); const k = await rcCounters(VX);
    const r1 = await code([refreshLp(VX), jrWd(VX, 1n * U)], [creator]);
    check("SA1b.BROKE-goal.junior-held-by-outsider-no-senior-left", live === 0n && r1 === String(RERR.oiLock),
      `live senior claim ${live} (C ${c.seniorClaim} = dead shares only), junior ${usd(j)}, RC records L ${k.rcL / U} S ${k.rcS / U}, LP flat: creator WithdrawJunior $1: ${r1}`); }

  // ================= A5/A6: dead-share residual
  { const t0 = await tokBal(frankTok); const r = await code([refreshLp(VD), exec(VD, frankD, frank, frankTok)], [frank]); const paid = (await tokBal(frankTok)) - t0;
    check("SA5a.one-share-exit-pays-one-atom", r === "LANDED" && paid === 1n, `frank ExecRedeem 1 share: ${r}, paid ${paid} atoms`);
    const j = await jv(VD); const r2 = await code([refreshLp(VD), jrWd(VD, j)], [creator]);
    const f = await lpOf(VD); const c = await cfgOf(VD);
    check("SA5b.full-junior-exit-lands", r2 === "LANDED", `creator WithdrawJunior all ${j} atoms: ${r2}`);
    const r3 = await code([refreshLp(VD), jrWd(VD, 1n)], [creator]);
    check("SA5c.dead-claim-stranded", lpV(f) === c.seniorClaim && c.seniorClaim === 1000n && r3 === String(LERR.juniorCover), `left in the LP: V ${lpV(f)} atoms, C ${c.seniorClaim}, S ${c.shares} (dead shares); WithdrawJunior 1 atom: ${r3}`); }

  // ================= A1 again: no time limit
  await waitUntil(sA1 + 120n);
  { const r = await code([refreshLp(VX), jrWd(VX, 1n * U)], [creator]);
    check("SA1c.junior-hold-persists", r === String(RERR.oiLock), `${(await slotNow()) - sA1} slots later, nothing changed by the outsider: creator WithdrawJunior $1: ${r}`); }

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLTV SELFATTACK E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV SELFATTACK E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
