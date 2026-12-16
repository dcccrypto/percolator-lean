/**
 * Council lean-ltv-r4 regression (lane lean-ltv-fix4, owner decision PROD-017: LTV ships CREATOR-ONLY for the beta). Rows are written for
 * the FIXED behaviour (LTV v6) so they go RED on the r4-reviewed LTV b1d0b280 (v5) and GREEN on v6. Run with LTV_EXIT_LANE=0.
 * Programs: RISK_ID = the RC-LTV-1 fixture (RC v3 + gate byte; it logs the gate it received), RCSTOCK_ID = stock RC v3 8feb7658.
 *   L1     finding 4 / veto A6: InitRoot refuses exitLane = 1 (1127), over the fixture RC and over the stock RC (which ignores the gate byte).
 *   L2     InitVault refuses a root that carries exitLane = 1 (a root written by an older ELF; injected here), creator-only or not (1127).
 *   L3/L4  creator-only vaults still work and book cfg.exitLane = 0; outside money is refused (1125 / 1046).
 *   L5     veto A6: the r4 Attacker's scenario (two RC holders, W = N/2, LP flat; the creator strips the LP). The row first tries to build the
 *          veto configuration (an exit-lane root); on v6 that is refused and the only creatable vault takes gate 0: the strip is refused by
 *          the RC's records gate (1029), both holders' closes land, the creator then exits in full. On v5 the strip lands and Core refuses
 *          both closes (108).
 *   L6     finding 2: the same through the creator's OWN senior share (senior payout on the lane, then Core 107 on the holders' closes).
 *   L7     every exit still lands on gate 0: stale-gate wait (1126); after WINDDOWN + ClearDeadLeg on the LP the taker's RC record still
 *          counts (1029) until anyone also clears the taker's dead leg and syncs the record (RC SyncRec); then the creator's senior exits in full.
 *   L8     a legacy cfg (allowOutside 1, exitLane 0) refuses outside deposits (K4d on v6).
 * Env: as ltv-findings3-e2e.ts.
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
  console.log(`ltv findings4 e2e: RPC ${RPC} core ${P.toBase58()} risk ${RP.toBase58()} (exit lane declared: ${LANE}) rcstock ${RCS.toBase58()} ltv ${LP_ID.toBase58()} relay ${FR.toBase58()}`);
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

  const ROOT_SZ = process.env.LTV_ROOT_SIZE ? Number(process.env.LTV_ROOT_SIZE) : ROOT_SIZE; // 304 = reviewed v3 ELF, 312 = v5
  const DEC = Keypair.generate().publicKey, DEC2 = Keypair.generate().publicKey, DEC3 = Keypair.generate().publicKey;
  const mkRoot = async (o: { rcProg: PublicKey; lane: boolean | number; owners?: PublicKey[] }) => {
    const r = await newAcct(LP_ID, ROOT_SZ);
    const ix = ltv.initRoot(LP_ID, { root: r.kp.publicKey, authority: funder.publicKey, programData: programDataOf(LP_ID), percolator: P, riskProgram: o.rcProg, feedRelay: FR,
      oracleGuardian: oracle.publicKey, dialAuth: riskAuth.publicKey, feedOwners: o.owners ?? [DEC, MOCK_PYTH], ...(typeof o.lane === "number" ? { exitLaneByte: o.lane } : { exitLane: o.lane }) });
    return { k: r.kp.publicKey, ixs: [r.ix, ix], kp: r.kp };
  };
  type VT = { cfg: PublicKey; pda: PublicKey; rc: RCX; M: RM; root: PublicKey };
  const initIx = (M: RM, rcx: RCX, c: PublicKey, pda: PublicKey, bump: number, root: PublicKey, allowOutside: boolean, relayCfg?: PublicKey) =>
    ltv.initVault(LP_ID, { cfg: c, payer: funder.publicKey, percolator: P, dex: DEX, market: M.market, lpPortfolio: rcx.lp, riskProgram: rcx.prog, riskCfg: rcx.cfg, ltvPda: pda, bump,
      allowOutside, cooldown: 150n, floorBps: 2000n, minJunior: 500n * U, juniorOwner: creator.publicKey, root, relayCfg: relayCfg ?? M.relayCfg });
  const mkVault = async (M: RM, o: { root?: PublicKey; rcProg?: PublicKey; allowOutside?: boolean } = {}): Promise<VT> => {
    const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey);
    const root = o.root!; const rcx = await mkRc(M.market, pda, o.rcProg ?? RP);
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

  // ================= roots: ROOT0 pins the fixture RC with exitLane = 0 (the only kind v6 can create), ROOT_STOCK pins stock RC v3
  const r0 = await mkRoot({ rcProg: RP, lane: false }); await send(r0.ixs, [r0.kp]); const ROOT0 = r0.k;
  const rS = await mkRoot({ rcProg: RCS, lane: false }); await send(rS.ixs, [rS.kp]); const ROOT_STOCK = rS.k;
  { let ok = false, d = "";
    try { const a = ltv.parseRoot(await acct(ROOT0)), b = ltv.parseRoot(await acct(ROOT_STOCK)); ok = a.version === 3 && !a.exitLane && !b.exitLane; d = `root v${a.version} exitLane=${a.exitLane}, stock root exitLane=${b.exitLane}`; }
    catch (e: any) { d = `no v5+ root layout (${String(e.message).slice(0, 60)})`; }
    check("L1b.root-without-lane-lands", ok, d); }
  // ================= L1 (finding 4, veto A6): no root may declare the exit lane
  { const r = await mkRoot({ rcProg: RP, lane: true });
    await expectFail("L1.root-exit-lane-refused", r.ixs, [r.kp], LERR.laneOff, "InitRoot exitLane = 1 pinning the RC-LTV-1 fixture (an RC that implements gate 1): the creator-only beta has no exit lane (PROD-017)"); }
  { const r = await mkRoot({ rcProg: RCS, lane: true });
    await expectFail("L1s.root-exit-lane-over-stock-rc-refused", r.ixs, [r.kp], LERR.laneOff, "InitRoot exitLane = 1 pinning stock RC v3, which ignores the gate byte (r4 finding 4)"); }
  { const r = await mkRoot({ rcProg: RP, lane: 2 });
    await expectFail("L1c.root-exit-lane-byte-2-refused", r.ixs, [r.kp], LERR.badParams, "InitRoot with exitLane byte 2 (K0b)"); }
  { const r = await mkRoot({ rcProg: RP, lane: 255 });
    await expectFail("L1d.root-exit-lane-byte-255-refused", r.ixs, [r.kp], LERR.badParams, "InitRoot with exitLane byte 255"); }

  // a root carrying exitLane = 1 that this ELF did not write (e.g. written by the v5 ELF before an in-place upgrade): byte 304 injected
  const legacyLaneRoot = async (rcProg: PublicKey, byte = 1) => { const r = await mkRoot({ rcProg, lane: false }); await send(r.ixs, [r.kp]);
    const live = Buffer.from((await acct(r.k)) as Buffer); live[304] = byte; await setAcctRaw(r.k, live, LP_ID); return r.k; };
  // ================= L2: InitVault refuses a root carrying the lane, creator-only or not
  { const R1 = await legacyLaneRoot(RP); const M = await mkRelayMarket(); const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M.market, pda, RP);
    await expectFail("L2.creator-only-vault-on-lane-root-refused", [c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, R1, false)], [c.kp], LERR.laneOff,
      "creator-only InitVault on a root whose exitLane byte is 1 (the r4 veto configuration: cfg.exitLane would be 1)"); }
  { const R1 = await legacyLaneRoot(RP); const M = await mkRelayMarket(); const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M.market, pda, RP);
    await expectFail("L2b.outside-vault-on-lane-root-refused", [c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, R1, true)], [c.kp], LERR.laneOff,
      "allowOutside InitVault on a root whose exitLane byte is 1"); }
  { const R2 = await legacyLaneRoot(RP, 2); const M = await mkRelayMarket(); const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M.market, pda, RP);
    await expectFail("L2c.vault-on-root-with-lane-byte-2-refused", [c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, R2, false)], [c.kp], LERR.laneOff,
      "creator-only InitVault on a root whose exitLane byte is 2 (only 0 is accepted)"); }

  // ================= L3 / L4: creator-only vaults work, book exitLane 0; outside money refused
  { const M = await mkRelayMarket(); let v: VT | null = null, why = "";
    try { v = await mkVault(M, { root: ROOT0, allowOutside: false }); } catch (e: any) { why = String(errCode(e) ?? errText(e).slice(0, 100)); }
    const c = v ? await cfgOf(v) : null;
    check("L3.creator-only-vault-books-no-lane", !!c && c.allowOutside === 0 && c.exitLane === 0 && c.version === ltv.CFG_VERSION, c ? `cfg v${c.version} allowOutside ${c.allowOutside} exitLane ${c.exitLane}` : `InitVault refused ${why}`);
    if (v) { await send([jrDep(v, 1000n * U)], [creator]);
      const h = await newAcct(LP_ID, SHARE_SIZE);
      const dep = ltv.depositSenior(LP_ID, { ...coreOf(v), cfg: v.cfg, holder: h.kp.publicKey, holderSigns: true, depositor: dave.publicKey, depositorTok: daveTok, amount: 100n * U, market: v.M.market });
      await expectFail("L4b.outsider-senior-deposit-refused", [refreshLp(v), h.ix, dep], [dave, h.kp], LERR.outsideClosed, "dave's $100 DepositSenior into a creator-only vault");
      const hc = await newAcct(LP_ID, SHARE_SIZE);
      const depC = ltv.depositSenior(LP_ID, { ...coreOf(v), cfg: v.cfg, holder: hc.kp.publicKey, holderSigns: true, depositor: creator.publicKey, depositorTok: creatorTok, amount: 100n * U, market: v.M.market });
      await expectLand("L4c.creator-senior-deposit-lands", [refreshLp(v), hc.ix, depC], [creator, hc.kp], "the creator's own $100 senior deposit"); } }
  { const M = await mkRelayMarket(); const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M.market, pda, RP);
    await expectFail("L4.outside-vault-refused", [c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, ROOT0, true)], [c.kp], LERR.noExitLane, "allowOutside InitVault on a root without the exit lane (K4)"); }

  // ================= L5 (veto A6) and L6 (finding 2): the r4 Attacker scenario, first trying to build the veto configuration
  const lw = async (sig: string) => ((await txLogs(sig)).find((l) => /Program log: 0x9c, /.test(l)) ?? "").replace("Program log: ", "");
  const closeT = (v: VT, t: TK, buys: boolean, q: bigint) => [refreshLp(v), refreshLeg(P, { dex: DEX, market: v.M.market, portfolio: t.pfl }), rcTrade(v, t, buys, q)];
  const vetoRoot = async (rcProg: PublicKey) => { const r = await mkRoot({ rcProg, lane: true }); const res = await code(r.ixs, [r.kp]);
    return { root: res === "LANDED" ? r.k : (rcProg.equals(RCS) ? ROOT_STOCK : ROOT0), fallback: rcProg.equals(RCS) ? ROOT_STOCK : ROOT0, lane: res === "LANDED", res }; };
  // the veto vault: on the veto root when it exists and InitVault accepts it, else on the creatable root (no FATAL under a mutant that
  // accepts the root but still refuses the vault); the row text records which one was used
  const vetoVault = async (M: RM, rcProg: PublicKey, vr: Awaited<ReturnType<typeof vetoRoot>>) => {
    try { return { v: await mkVault(M, { root: vr.root, rcProg, allowOutside: false }), note: vr.res }; }
    catch (e: any) { return { v: await mkVault(M, { root: vr.fallback, rcProg, allowOutside: false }), note: `${vr.res}, InitVault on it ${errCode(e) ?? "refused"}` }; } };
  const txOut = async (ixs: TransactionInstruction[], signers: Keypair[]) => { try { const sig = await send(ixs, signers); return { r: "LANDED", g: await lw(sig) }; } catch (e: any) { return { r: String(errCode(e) ?? errText(e).replace(/\s+/g, " ").slice(0, 160)), g: "" }; } };
  for (const mode of ["fixture", "stock"] as const) {
    const rcProg = mode === "fixture" ? RP : RCS; const vr = await vetoRoot(rcProg);
    const MA = await mkRelayMarket(); const va = await vetoVault(MA, rcProg, vr); const VA = va.v;
    await send([jrDep(VA, 2000n * U)], [creator]);
    const alice = await mkTaker(10_000n * U), bobT = await mkTaker(10_000n * U);
    const v0 = await vOf(VA); const mk = parseMarket(await acct(MA.market)).markPrice; const NA = rc.nCap(v0, 30_000n, mk) / 2n;
    const oa = await code([refreshLp(VA), rcTrade(VA, alice, true, NA)], [alice.kp]); const ob = await code([refreshLp(VA), rcTrade(VA, bobT, false, NA)], [bobT.kp]);
    const f0 = await lpOf(VA); const c0 = await cfgOf(VA);
    const t0 = await tokBal(creatorTok); const s = await txOut([refreshLp(VA), jrWd(VA, f0.capital)], [creator]); const took = (await tokBal(creatorTok)) - t0;
    const ra = await code(closeT(VA, alice, false, NA), [alice.kp]); const rb = await code(closeT(VA, bobT, true, NA), [bobT.kp]);
    const sfx = mode === "fixture" ? "" : "s";
    check(`L5${sfx}.creator-cannot-strip-lp-under-rc-holders`, oa === "LANDED" && ob === "LANDED" && s.r === String(RERR.oiLock) && took === 0n,
      `[${mode} RC] veto root (exitLane = 1): ${va.note}; vault cfg.exitLane ${c0.exitLane}, allowOutside ${c0.allowOutside}; alice / bob open ${NA} raw each through the RC (W = N/2, LP flat: ${f0.legs.every((l: any) => l.sideName === "flat")}); creator WithdrawJunior of the whole LP ${usd(f0.capital)}: ${s.r}${s.g ? `, RC log "${s.g}"` : ""}, took ${usd(took)} (want ${RERR.oiLock}: the RC's records gate keeps the holders' cushion)`);
    check(`L5${sfx}b.rc-holders-covered-exits-land`, ra === "LANDED" && rb === "LANDED", `alice close: ${ra}; bob close: ${rb} (the r4 veto: 108 / 108 after a lane strip)`);
    { const f = await lpOf(VA); const t1 = await tokBal(creatorTok); const e = await txOut([refreshLp(VA), jrWd(VA, f.capital)], [creator]); const got = (await tokBal(creatorTok)) - t1;
      check(`L5${sfx}c.creator-full-exit-after-holders-close`, e.r === "LANDED" && got === f.capital && (mode === "stock" || /^0x9c, 0x[0-9a-f]+, 0x0, /.test(e.g)),
        `creator WithdrawJunior of the whole LP ${usd(f.capital)} once both holders closed: ${e.r}, got ${usd(got)}${e.g ? `, RC log "${e.g}" (gate 0x0 = records)` : ""}`); }
  }
  { // L6 (finding 2): the creator's OWN senior share; on v5 a lane root pays it on gate 1 and strips the LP under the holders (Core 107)
    const vr = await vetoRoot(RP); const MB = await mkRelayMarket(); const vb = await vetoVault(MB, RP, vr); const VB = vb.v;
    await send([jrDep(VB, 500n * U)], [creator]); const hB = await srDep(VB, creator, creatorTok, 1500n * U);
    await send([req(VB, hB, creator, parseShare(await acct(hB)).shares)], [creator]); const tReq = (await slotNow()) + 152n;
    const alice = await mkTaker(10_000n * U), bobT = await mkTaker(10_000n * U);
    const v0 = await vOf(VB); const mk = parseMarket(await acct(MB.market)).markPrice; const NB = rc.nCap(v0, 30_000n, mk) / 2n;
    const oa = await code([refreshLp(VB), rcTrade(VB, alice, true, NB)], [alice.kp]); const ob = await code([refreshLp(VB), rcTrade(VB, bobT, false, NB)], [bobT.kp]);
    await waitUntil(tReq);
    const h0 = parseShare(await acct(hB)); const c0 = await cfgOf(VB);
    const t0 = await tokBal(creatorTok); const s = await txOut([refreshLp(VB), exec(VB, hB, creator, creatorTok)], [creator]); const paid = (await tokBal(creatorTok)) - t0;
    const ra = await code(closeT(VB, alice, false, NB), [alice.kp]); const rb = await code(closeT(VB, bobT, true, NB), [bobT.kp]);
    check("L6.creator-senior-exit-cannot-strip-lp-under-rc-holders", oa === "LANDED" && ob === "LANDED" && s.r === String(RERR.oiLock) && paid === 0n,
      `veto root: ${vb.note}; cfg.exitLane ${c0.exitLane}; junior $500, the creator's own senior ${usd(h0.reqValue)} requested; alice / bob ${NB} raw each (W = N(V ${usd(v0)})/2); creator ExecRedeem: ${s.r}${s.g ? `, RC log "${s.g}"` : ""}, paid ${usd(paid)} (want ${RERR.oiLock})`);
    check("L6b.rc-holders-covered-exits-land", ra === "LANDED" && rb === "LANDED", `alice close: ${ra}; bob close: ${rb} (v5 lane: Core 107, the LP kept only the junior)`);
    const t1 = await tokBal(creatorTok); const e = await txOut([refreshLp(VB), exec(VB, hB, creator, creatorTok)], [creator]); const p2 = (await tokBal(creatorTok)) - t1;
    check("L6c.creator-senior-exits-after-holders-close", e.r === "LANDED" && p2 === h0.reqValue && /^0x9c, 0x[0-9a-f]+, 0x0, /.test(e.g),
      `creator ExecRedeem ${usd(h0.reqValue)} once both holders closed: ${e.r}, paid ${usd(p2)}, RC log "${e.g}" (want gate 0x0)`); }

  // ================= L7: the stale gate and its permissionless escape on a creator-only vault (gate 0)
  { const MS = await mkRelayMarket({ maxStaleness: 40n }); const VS = await mkVault(MS, { root: ROOT0, allowOutside: false });
    await send([jrDep(VS, 600n * U)], [creator]); const hS = await srDep(VS, creator, creatorTok, 1000n * U);
    const tS = await mkTaker(10_000n * U); await writeSource(MS.src, params.initPrice); await send([crankIx(MS)], []);
    const openS = await code([refreshLp(VS), rcTrade(VS, tS, true, 30n * U)], [tS.kp]);
    await send([req(VS, hS, creator, parseShare(await acct(hS)).shares)], [creator]); await waitUntil((await slotNow()) + 152n);
    const f = await lpOf(VS); const c = await cfgOf(VS); const mS = parseMarket(await acct(MS.market)); const age = BigInt(await slotNow()) - BigInt(mS.lastOracleSlot);
    const r = await code([refreshLp(VS), exec(VS, hS, creator, creatorTok)], [creator]);
    check("L7.stale-exit-waits-when-the-junior-is-below-im", openS === "LANDED" && age > 40n && r === String(LERR.staleHold),
      `creator-only, oracle age ${age} > 40, LP open (IM ${usd(f.totalIm)}, V ${usd(f.capital + f.totalLockedMm)}, C ${usd(c.seniorClaim)}): the creator's senior ExecRedeem ${r} (want ${LERR.staleHold})`);
    const rw = await code([startWindDown(P, { market: MS.market })], []); const rcl = await code([clearDeadLeg(P, { dex: DEX, market: MS.market, portfolio: VS.rc.lp })], []);
    const k = await rcCounters(VS); const h = parseShare(await acct(hS));
    // gate 0: the taker's RC record still counts after the LP's leg is cleared, so the exit waits on the records gate (1029) ...
    const e0 = await code([refreshLp(VS), exec(VS, hS, creator, creatorTok)], [creator]);
    check("L7b.records-still-count-after-the-lp-leg-is-cleared", rw === "LANDED" && rcl === "LANDED" && k.rcL > 0n && e0 === String(RERR.oiLock),
      `StartWindDown: ${rw}; ClearDeadLeg on the LP: ${rcl} (LP flat); the taker's RC record rcL ${k.rcL} rcS ${k.rcS} still counts: the creator's senior ExecRedeem ${e0} (want ${RERR.oiLock})`);
    // ... until anyone clears the taker's dead leg too and syncs the record (both permissionless): then the exit lands in full
    const rct = await code([clearDeadLeg(P, { dex: DEX, market: MS.market, portfolio: tS.pfl })], []);
    const rsy = await code(ltv.syncStaleRecords(VS.rc.prog, { riskCfg: VS.rc.cfg, market: MS.market, takerPortfolios: [tS.pfl] }), []);
    const k2 = await rcCounters(VS); const t0 = await tokBal(creatorTok);
    const e = await txOut([refreshLp(VS), exec(VS, hS, creator, creatorTok)], [creator]); const paid = (await tokBal(creatorTok)) - t0;
    check("L7c.escape-winddown-cleardeadlegs-syncrec-then-exit", rct === "LANDED" && rsy === "LANDED" && k2.rcL === 0n && k2.rcS === 0n && e.r === "LANDED" && paid === h.reqValue && /^0x9c, 0x[0-9a-f]+, 0x0, /.test(e.g),
      `ClearDeadLeg on the taker: ${rct}; SyncRec (RC op 6) on the taker's record: ${rsy}; RC records rcL ${k2.rcL} rcS ${k2.rcS}; the creator's senior ExecRedeem ${e.r}, RC log "${e.g}", paid ${usd(paid)} = request ${usd(h.reqValue)}`); }

  // ================= L8 (K4d on v6): a legacy cfg (allowOutside 1, exitLane 0) takes no outside money
  { const M = await mkRelayMarket(); const V8 = await mkVault(M, { root: ROOT0, allowOutside: false }); await send([jrDep(V8, 1000n * U)], [creator]);
    const live = Buffer.from((await acct(V8.cfg)) as Buffer); live[5] = 1; live[7] = 0; await setAcctRaw(V8.cfg, live, LP_ID);
    const h = await newAcct(LP_ID, SHARE_SIZE);
    const dep = ltv.depositSenior(LP_ID, { ...coreOf(V8), cfg: V8.cfg, holder: h.kp.publicKey, holderSigns: true, depositor: dave.publicKey, depositorTok: daveTok, amount: 100n * U, market: V8.M.market });
    await expectFail("L8.legacy-cfg-without-lane-refuses-outside-deposits", [refreshLp(V8), h.ix, dep], [dave, h.kp], LERR.noExitLane, "dave's $100 DepositSenior into a cfg injected with allowOutside 1, exitLane 0"); }

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ ltv: LP_ID.toBase58(), risk: RP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLTV FINDINGS4 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV FINDINGS4 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
