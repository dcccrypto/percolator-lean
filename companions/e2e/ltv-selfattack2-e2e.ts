/**
 * Self-attack round 2 (independent adversarial review of LTV v5b, lane lean-ltv-fix3). Rows are OBSERVATIONS: "ok" = the observed
 * behaviour matches what the reviewer predicted from the code (an "ok" on a BROKE row means the attack worked). Harness copied from
 * ltv-selfattack-e2e.ts (same env). Rows:
 *   SB2*  A3/R: stale gate 1126 with junior < LP IM; junior frozen; permissionless escape StartWindDown + ClearDeadLeg; junior gains 0.
 *   SB4*  A5/A3: gate boundary to the atom (J = IM - 1 waits 1126, J = IM lands, pays the request, junior unchanged).
 *   SB1*  A1/A4: junior lane once no live senior is left (SA1b fix) and an outsider's 1-atom senior deposit that re-locks it.
 *   SB6*  A1/PROP: outsider one-sided RC open at N: how much senior exit Core holds (R30b magnitude).
 *   SB5*  A2: market at maxOi: senior exit lands, a further open is refused by Core.
 *   SB7*  A4: a legacy cfg (exitLane byte 0, allowOutside 1): outside deposit refused 1125; an existing senior is behind the records gate.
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
  const mkRelayMarket = async (o: { maxStaleness?: bigint; maxOi?: bigint } = {}): Promise<RM> => {
    const rcfg = await newAcct(FR, RELAY_CFG_SIZE), m = await newAcct(P, MARKET_SIZE);
    const shard = nextShard++; const [srcKey, srcBump] = derivePushFeed(MOCK_PUSH, shard, FEED_ID);
    const [pda, bump] = deriveRelayPda(FR, rcfg.kp.publicKey); const px = params.initPrice;
    await writeSource(srcKey, px);
    const rootIdx = relayRegCount; await send([registerSource(FR, { registrar: relayRegistrar.publicKey, source: srcKey, sourceType: SOURCE_PYTH_V2, shard, bump: srcBump })], [relayRegistrar]); relayRegCount++;
    await send([rcfg.ix, m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: pda, params: { ...params, initPrice: px, maxStaleness: o.maxStaleness ?? params.maxStaleness, maxOi: o.maxOi ?? params.maxOi } }),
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
  const mallory = Keypair.generate(); const malTok = await tokFor(mallory.publicKey, 10n * U);
  const jOf = (f: any, c: bigint) => { const v = lpV(f); return v - (v < c ? v : c); };
  const liveOf = (c: { seniorClaim: bigint; shares: bigint }) => c.shares === 0n ? 0n : c.seniorClaim - (1000n * c.seniorClaim / c.shares < c.seniorClaim ? 1000n * c.seniorClaim / c.shares : c.seniorClaim);
  const guard = async (id: string, f: () => Promise<void>) => { try { await f(); } catch (e: any) { check(id, false, `harness error: ${String(e?.message ?? e).slice(0, 200)}`); } };

  // ---- SB2 setup: stale market (maxStaleness 40), junior 600 < LP IM 900 (taker 30 units), bob 200 + dave 800
  const MS = await mkRelayMarket({ maxStaleness: 40n }); const VS = await mkVault(MS);
  await send([jrDep(VS, 600n * U)], [creator]);
  const bobS = await srDep(VS, bob, bobTok, 200n * U); await srDep(VS, dave, daveTok, 800n * U);
  const tS = await mkTaker(10_000n * U);
  await writeSource(MS.src, params.initPrice); await send([crankIx(MS)], []);
  const openS = await code([refreshLp(VS), rcTrade(VS, tS, true, 30n * U)], [tS.kp]);
  await send([req(VS, bobS, bob, parseShare(await acct(bobS)).shares)], [bob]); await noteReq();

  // ---- SB4 setup: same shape on a second stale market; the junior is topped up to IM - 1 after the cooldown
  const MB = await mkRelayMarket({ maxStaleness: 40n }); const VB = await mkVault(MB);
  await send([jrDep(VB, 600n * U)], [creator]);
  const carolB = await srDep(VB, carol, carolTok, 200n * U); await srDep(VB, erin, erinTok, 800n * U);
  const tB = await mkTaker(10_000n * U);
  await writeSource(MB.src, params.initPrice); await send([crankIx(MB)], []);
  const openB = await code([refreshLp(VB), rcTrade(VB, tB, true, 30n * U)], [tB.kp]);
  await send([req(VB, carolB, carol, parseShare(await acct(carolB)).shares)], [carol]); await noteReq();

  // ---- SB1 setup: hedged pair W = N, LP flat, bob the only senior (as SA1)
  const MX = await mkRelayMarket(); const VX = await mkVault(MX);
  await send([jrDep(VX, 2000n * U)], [creator]);
  const bobX = await srDep(VX, bob, bobTok, 1000n * U);
  await send([req(VX, bobX, bob, parseShare(await acct(bobX)).shares)], [bob]); await noteReq();
  const mA = await mkTaker(10_000n * U), mB = await mkTaker(10_000n * U);
  const NX = rc.nCap(await vOf(VX), 30_000n, parseMarket(await acct(MX.market)).markPrice);
  const xA = await code([rcTrade(VX, mA, true, NX)], [mA.kp]); const xB = await code([refreshLp(VX), rcTrade(VX, mB, false, NX)], [mB.kp]);
  check("SB1.setup-hedged-pair", xA === "LANDED" && xB === "LANDED" && (await lpOf(VX)).legs.every((l: any) => l.sideName === "flat"), `mallory A/B ${NX / U} units each: ${xA} / ${xB}, LP flat`);

  // ---- SB6 setup: outsider one-sided open of N; bob requests his whole 1000
  const MR = await mkRelayMarket(); const VR = await mkVault(MR);
  await send([jrDep(VR, 2000n * U)], [creator]);
  const bobR = await srDep(VR, bob, bobTok, 1000n * U);
  const tR = await mkTaker(10_000n * U);
  const NR = rc.nCap(await vOf(VR), 30_000n, parseMarket(await acct(MR.market)).markPrice);
  const capR0 = parsePortfolio(await acct(tR.pfl)).capital;
  const openR = await code([refreshLp(VR), rcTrade(VR, tR, true, NR)], [tR.kp]);
  await send([req(VR, bobR, bob, parseShare(await acct(bobR)).shares)], [bob]); await noteReq();

  // ---- SB5 setup: market maxOi 20 units; junior 700, dave 300; taker opens 20 (OI at max)
  let MO: RM | null = null, VO: VT | null = null, daveO: PublicKey | null = null, openO = "skipped", open2 = "skipped";
  const pO = marketParamsProblem({ ...params, maxOi: 20n * U } as any);
  if (!pO) { MO = await mkRelayMarket({ maxOi: 20n * U }); VO = await mkVault(MO);
    await send([jrDep(VO, 700n * U)], [creator]); daveO = await srDep(VO, dave, daveTok, 300n * U);
    const t1 = await mkTaker(10_000n * U), t2 = await mkTaker(10_000n * U);
    openO = await code([refreshLp(VO), rcTrade(VO, t1, true, 20n * U)], [t1.kp]);
    open2 = await code([refreshLp(VO), rcTrade(VO, t2, true, 1n * U)], [t2.kp]);
    await send([req(VO, daveO, dave, parseShare(await acct(daveO)).shares)], [dave]); await noteReq(); }
  { const m = MO ? parseMarket(await acct(MO.market)) : null;
    check("SB5.setup-at-maxOi", openO === "LANDED" && open2 !== "LANDED" && !!m && m.oiLong === 20n * U, `maxOi 20 units (params problem: ${pO ?? "none"}): open 20 ${openO}; one more unit ${open2}; OI long ${m ? m.oiLong / U : "-"}`); }

  // ---- SB7 setup: lane vault, bob senior 100, hedged pair, then the cfg's exitLane byte is set to 0 (a v2 / v3 cfg reads 0 there)
  const ML = await mkRelayMarket(); const VL = await mkVault(ML);
  await send([jrDep(VL, 2000n * U)], [creator]);
  const bobL = await srDep(VL, bob, bobTok, 1000n * U);
  await send([req(VL, bobL, bob, parseShare(await acct(bobL)).shares)], [bob]); await noteReq();
  const lA = await mkTaker(10_000n * U), lB = await mkTaker(10_000n * U);
  const NL = rc.nCap(await vOf(VL), 30_000n, parseMarket(await acct(ML.market)).markPrice);
  const yA = await code([rcTrade(VL, lA, true, NL)], [lA.kp]); const yB = await code([refreshLp(VL), rcTrade(VL, lB, false, NL)], [lB.kp]);
  await guard("SB7.setup", async () => { const info = await conn.getAccountInfo(VL.cfg, "confirmed"); const d = Buffer.from(info!.data); const before = d[7]; d[7] = 0;
    await setAcctRaw(VL.cfg, d, LP_ID, info!.lamports); const after = (await acct(VL.cfg))[7];
    check("SB7.setup-legacy-cfg", yA === "LANDED" && yB === "LANDED" && before === 1 && after === 0, `hedged pair ${NL / U} units: ${yA}/${yB}; cfg byte 7 (exitLane) ${before} -> ${after} (legacy v2/v3 layout: zero padding)`);
    const h = await newAcct(LP_ID, SHARE_SIZE);
    const r = await code([h.ix, ltv.depositSenior(LP_ID, { ...coreOf(VL), cfg: VL.cfg, holder: h.kp.publicKey, holderSigns: true, depositor: carol.publicKey, depositorTok: carolTok, amount: 10n * U, market: ML.market })], [carol, h.kp]);
    check("SB7a.legacy-cfg-refuses-outside-money", r === String(LERR.noExitLane), `carol DepositSenior 10 into the legacy cfg (allowOutside 1, exitLane 0): ${r} (want 1125)`); });

  await waitUntil(lastReq);

  // ================= SB2: stale hold, junior frozen, escape, junior gains nothing
  await guard("SB2", async () => {
    await send([refreshLp(VS)], []);
    const f = await lpOf(VS); const c0 = await cfgOf(VS); const v = lpV(f); const j = jOf(f, c0.seniorClaim);
    const age = (await slotNow()) - BigInt(parseMarket(await acct(MS.market)).lastOracleSlot);
    const r = await code([refreshLp(VS), exec(VS, bobS, bob, bobTok)], [bob]);
    const coreOk = parseShare(await acct(bobS)).reqValue <= f.capital + f.totalLockedMm - f.totalIm;
    check("SB2a.stale-hold-1126", openS === "LANDED" && r === String(LERR.staleHold), `age ${age} > 40, LP open: V ${usd(v)} IM ${usd(f.totalIm)} C ${usd(c0.seniorClaim)} J ${usd(j)} < IM; bob ExecRedeem: ${r} (want 1126); Core's own rule would allow it: ${coreOk}`);
    const rj = await code([refreshLp(VS), jrWd(VS, 1n * U)], [creator]);
    check("SB2b.junior-frozen-during-hold", rj !== "LANDED", `creator WithdrawJunior $1 during the hold: ${rj}`);
    const rw = await code([startWindDown(P, { market: MS.market })], []);
    const rc1 = await code([clearDeadLeg(P, { dex: DEX, market: MS.market, portfolio: VS.rc.lp })], []);
    const f2 = await lpOf(VS); const c1 = await cfgOf(VS); const j1 = jOf(f2, c1.seniorClaim); const h = parseShare(await acct(bobS));
    check("SB2c.escape-permissionless", rw === "LANDED" && rc1 === "LANDED" && f2.legs.every((l: any) => l.sideName === "flat"), `unrelated fee payer: StartWindDown ${rw}, ClearDeadLeg(LP) ${rc1}; LP flat; V ${usd(v)} -> ${usd(lpV(f2))}, IM -> ${usd(f2.totalIm)}`);
    const t0 = await tokBal(bobTok); const r2 = await code([refreshLp(VS), exec(VS, bobS, bob, bobTok)], [bob]); const paid = (await tokBal(bobTok)) - t0;
    const f3 = await lpOf(VS); const c2 = await cfgOf(VS); const j2 = jOf(f3, c2.seniorClaim);
    check("SB2d.exit-after-escape-exact-junior-gains-0", r2 === "LANDED" && paid === h.reqValue && j2 === j1 && c1.seniorClaim - c2.seniorClaim === paid,
      `bob ExecRedeem: ${r2}, paid ${paid} atoms (request ${h.reqValue}); claim burned ${c1.seniorClaim - c2.seniorClaim}; junior ${j1} -> ${j2} atoms`);
  });

  // ================= SB4: gate boundary to the atom
  await guard("SB4", async () => {
    await send([refreshLp(VB)], []);
    let f = await lpOf(VB); let c = await cfgOf(VB); let j = jOf(f, c.seniorClaim);
    const d = f.totalIm - 1n - j; let rd = "none";
    if (d > 0n) rd = await code([jrDep(VB, d)], [creator]);
    await send([refreshLp(VB)], []); f = await lpOf(VB); c = await cfgOf(VB); j = jOf(f, c.seniorClaim);
    const age = (await slotNow()) - BigInt(parseMarket(await acct(MB.market)).lastOracleSlot);
    const r = await code([refreshLp(VB), exec(VB, carolB, carol, carolTok)], [carol]);
    check("SB4a.J-eq-IM-minus-1-waits", openB === "LANDED" && j + 1n === f.totalIm && r === String(LERR.staleHold), `age ${age}: top-up ${d} atoms (${rd}); J ${j} vs IM ${f.totalIm} (J - IM = ${j - f.totalIm}); carol ExecRedeem: ${r} (want 1126)`);
    const r1 = await code([jrDep(VB, 1n)], [creator]);
    await send([refreshLp(VB)], []); f = await lpOf(VB); c = await cfgOf(VB); j = jOf(f, c.seniorClaim); const h = parseShare(await acct(carolB));
    const t0 = await tokBal(carolTok); const r2 = await code([refreshLp(VB), exec(VB, carolB, carol, carolTok)], [carol]); const paid = (await tokBal(carolTok)) - t0;
    const f2 = await lpOf(VB); const c2 = await cfgOf(VB); const j2 = jOf(f2, c2.seniorClaim);
    check("SB4b.J-eq-IM-lands-exact", r1 === "LANDED" && j === f.totalIm && r2 === "LANDED" && paid === h.reqValue && j2 === j,
      `+1 atom (${r1}): J ${j} == IM ${f.totalIm}; carol ExecRedeem on the stale mark: ${r2}, paid ${paid} (request ${h.reqValue}); junior ${j} -> ${j2}`);
  });

  // ================= SB1: junior lane once no live senior, and the 1-atom re-lock
  await guard("SB1", async () => {
    const h = parseShare(await acct(bobX)); const t0 = await tokBal(bobTok); const r = await code([refreshLp(VX), exec(VX, bobX, bob, bobTok)], [bob]); const paid = (await tokBal(bobTok)) - t0;
    const c = await cfgOf(VX); const k = await rcCounters(VX); const j = await jv(VX);
    const r1 = await code([refreshLp(VX), jrWd(VX, 1n * U)], [creator]);
    check("SB1a.R-SA1b-junior-on-lane-no-live-senior", r === "LANDED" && paid === h.reqValue && liveOf(c) === 0n && r1 === "LANDED",
      `bob exits ${usd(paid)} (${r}); live ${liveOf(c)}, records L ${k.rcL / U} S ${k.rcS / U}, junior ${usd(j)}: creator WithdrawJunior $1: ${r1}`);
    const hm = await newAcct(LP_ID, SHARE_SIZE);
    const rm = await code([hm.ix, ltv.depositSenior(LP_ID, { ...coreOf(VX), cfg: VX.cfg, holder: hm.kp.publicKey, holderSigns: true, depositor: mallory.publicKey, depositorTok: malTok, amount: 1n, market: MX.market })], [mallory, hm.kp]);
    const c2 = await cfgOf(VX); const sh = rm === "LANDED" ? parseShare(await acct(hm.kp.publicKey)).shares : 0n;
    check("SB1b.outsider-1-atom-senior-deposit", rm === "LANDED" && liveOf(c2) === 1n, `mallory DepositSenior 1 atom: ${rm}, ${sh} share; live claim ${liveOf(c2)}`);
    const j2 = await jv(VX); const r2 = await code([refreshLp(VX), jrWd(VX, 1n * U)], [creator]);
    const NV = rc.nCap(await vOf(VX), 30_000n, parseMarket(await acct(MX.market)).markPrice);
    check("SB1c.BROKE.junior-relocked-for-1-atom", r2 === String(RERR.oiLock), `junior ${usd(j2)}, W ${k.rcL / U} vs N(V) ${NV / U} units: creator WithdrawJunior $1 after mallory's 1 atom: ${r2} (1029 = the SA1b hold is back)`);
    const r3 = await code([refreshLp(VX), jrWd(VX, 1n * U)], [creator]);
    check("SB1d.hold-no-action-by-creator-clears", r3 === String(RERR.oiLock), `again: ${r3}; the creator cannot redeem mallory's share (only its owner can RequestRedeem)`);
  });

  // ================= SB6: one-sided outsider open, how much senior exit Core holds
  await guard("SB6", async () => {
    await send([refreshLp(VR)], []); const f = await lpOf(VR); const hr = exitLaneHeadroom(f); const t = parsePortfolio(await acct(tR.pfl));
    const r = await code([refreshLp(VR), exec(VR, bobR, bob, bobTok)], [bob]);
    check("SB6a.outsider-open-holds-seniors", openR === "LANDED" && r === "107",
      `taker one-sided ${NR / U} units (${openR}); taker capital ${usd(capR0)} -> ${usd(t.capital)}, taker IM ${usd(t.totalIm)}; LP V ${usd(lpV(f))} IM ${usd(f.totalIm)} -> Core headroom ${usd(hr)}; bob's 1000 ExecRedeem: ${r} (107 = Core holds ${usd(1000n * U - hr)} while the open stays)`);
  });

  // ================= SB5: senior exit with the market at maxOi
  await guard("SB5", async () => { if (!VO || !daveO) { check("SB5a.exit-at-maxOi", false, "setup skipped"); return; }
    const h = parseShare(await acct(daveO)); const t0 = await tokBal(daveTok); const r = await code([refreshLp(VO), exec(VO, daveO, dave, daveTok)], [dave]); const paid = (await tokBal(daveTok)) - t0;
    check("SB5a.exit-at-maxOi", r === "LANDED" && paid === h.reqValue, `dave ExecRedeem ${usd(h.reqValue)} with OI at maxOi: ${r}, paid ${usd(paid)}`); });

  // ================= SB7b: the legacy cfg's existing senior is behind the records gate
  await guard("SB7", async () => {
    const r = await code([refreshLp(VL), exec(VL, bobL, bob, bobTok)], [bob]);
    check("SB7b.legacy-cfg-senior-on-records-gate", r === String(RERR.oiLock), `bob (pre-existing senior of the legacy cfg) ExecRedeem 1000 over the hedged pair: ${r} (1029 = r3 veto-1 lock still applies to legacy cfgs)`); });

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLTV SELFATTACK2 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV SELFATTACK2 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
