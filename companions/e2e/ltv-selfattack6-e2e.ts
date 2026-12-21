/**
 * Self-attack round 3, class A2 (OI / capacity at maxOi) on LTV v6 (ELF c3709199, creator-only, gate 0 on every withdrawal).
 * Defensive, local surfpool only. Every row asserts an INVARIANT (I3 holders' covered closes land / I4 creator exits land once the
 * blocker clears / I5 exact payouts + conservation); a FAIL row is evidence against the invariant, a SETUP-CRASH row is a harness problem.
 *   A   one-sided outsider at CORE maxOi (Core cap 45 u < RC N 90 u): opens Q-1, +1 (at cap), +1 (114); junior at the RC bound +1 atom / exact;
 *       one outsider close; bound again; final close; creator full exit.
 *   R   one-sided outsider at the RC's N (Core maxOi far above): +1 atom refused by the RC; junior refused; close; full exit.
 *   S   hedged pair both sides at CORE maxOi (93 u), creator's own SENIOR shares redeem at the RC bound +1 atom / exact; holders close; refused
 *       request lands after.
 *   T0/T/TC/Ts  hedged pair on a tie-tight market (λ 2.5x, im 3990 + fee 10, λ·(im+fee) = 1e8); the creator withdraws to the exact RC bound;
 *       T0 same mark, T mark +1%, TC control (no withdrawal, +1%), Ts = T on stock RC v3 8feb7658. Question: do the holders' FULL covered
 *       closes still land (I3)? If not, rows 3e try the split-close escape.
 *   G/GC  the same on the standard market (λ 3x, im 3000 + fee 10 = 0.903 of the bound), mark +12%, and its control.
 * Env: as ltv-findings4-e2e.ts (run-ltv-r4.sh ... 0 ltv-selfattack6-e2e.ts). Helpers copied from ltv-findings4-e2e.ts.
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


// ---------------------------------------------------------------- self-attack round 3 (class A2: OI / capacity at maxOi)
async function main() {
  console.log(`ltv selfattack6 (A2) e2e: RPC ${RPC} core ${P.toBase58()} risk ${RP.toBase58()} rcstock ${RCS.toBase58()} ltv ${LP_ID.toBase58()} relay ${FR.toBase58()}`);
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

  const [creator, oracle, riskAuth, riskKey, feeSink] = Array.from({ length: 5 }, () => Keypair.generate());
  const tokFor = async (owner: PublicKey, amt = 0n) => { await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: owner, lamports: 20_000_000 })], []); const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const creatorTok = await tokFor(creator.publicKey, 200_000_000n * U);

  const params = { initPrice: 100_000_000n, imBps: 3000n, mmBps: 1500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 150n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: feeSink.publicKey };
  await send([initRoot(FR, { authority: funder.publicKey, registrar: relayRegistrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })], []);
  type RM = { market: PublicKey; relayCfg: PublicKey; src: PublicKey; pda: PublicKey };
  type MO = { maxOi?: bigint; imBps?: bigint; tradeFeeBps?: bigint };
  const mkRelayMarket = async (o: MO = {}): Promise<RM> => {
    const mp = { ...params, maxOi: o.maxOi ?? params.maxOi, imBps: o.imBps ?? params.imBps, tradeFeeBps: o.tradeFeeBps ?? params.tradeFeeBps };
    const prob = marketParamsProblem(mp as any); if (prob) throw new Error(`market params: ${prob}`);
    const rcfg = await newAcct(FR, RELAY_CFG_SIZE), m = await newAcct(P, MARKET_SIZE);
    const shard = nextShard++; const [srcKey, srcBump] = derivePushFeed(MOCK_PUSH, shard, FEED_ID);
    const [pda, bump] = deriveRelayPda(FR, rcfg.kp.publicKey);
    await writeSource(srcKey, mp.initPrice);
    const rootIdx = relayRegCount; await send([registerSource(FR, { registrar: relayRegistrar.publicKey, source: srcKey, sourceType: SOURCE_PYTH_V2, shard, bump: srcBump })], [relayRegistrar]); relayRegCount++;
    await send([rcfg.ix, m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: pda, params: mp }),
      initRelay(FR, { cfg: rcfg.kp.publicKey, percolator: P, source: srcKey, guardian: oracle.publicKey, feedOrMarket: m.kp.publicKey,
        params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: 60n, maxConfBps: 50n, feedId: FEED_ID, pdaBump: bump, ewmaAlphaBps: 5000n, ewmaMaxDevBps: 500n, multBps: 0n, minFundDt: 1n, rootIdx } })], [rcfg.kp, m.kp]);
    return { market: m.kp.publicKey, relayCfg: rcfg.kp.publicKey, src: srcKey, pda };
  };
  const crankIx = (M: RM) => relayCrank(FR, { cfg: M.relayCfg, market: M.market, source: M.src, relayPda: M.pda, percolator: P });
  const moveTo = async (M: RM, target: bigint) => {
    for (let i = 0; i < 60; i++) {
      const mk = parseMarket(await acct(M.market)).markPrice; if (mk === target) return i;
      await writeSource(M.src, target); await send([crankIx(M)], []); await waitUntil((await slotNow()) + 1n);
    }
    throw new Error(`mark did not reach ${target}`);
  };
  const dials = (lpAuth: PublicKey, lam: bigint): Dials => ({
    lambdaBps: lam, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: 300n,
    thr: [1_000_000_000n, 10_000_000_000n, 100_000_000_000n], lev: [300n, 320n, 333n], epochSlots: 9_000n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1, riskAuth: riskAuth.publicKey, lpAuth, riskKey: riskKey.publicKey });
  type RCX = { cfg: PublicKey; lp: PublicKey; pda: PublicKey; prog: PublicKey; lam: bigint };
  const mkRc = async (market: PublicKey, lpAuth: PublicKey, rcProg: PublicKey, lam: bigint): Promise<RCX> => {
    const cfg = await newAcct(rcProg, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [pda, bump] = deriveRcPda(rcProg, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(rcProg, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: pda, bump, dials: dials(lpAuth, lam) })], [cfg.kp, lp.kp]);
    return { cfg: cfg.kp.publicKey, lp: lp.kp.publicKey, pda, prog: rcProg, lam };
  };
  const ROOT_SZ = process.env.LTV_ROOT_SIZE ? Number(process.env.LTV_ROOT_SIZE) : ROOT_SIZE;
  const DEC = Keypair.generate().publicKey;
  const mkRoot = async (rcProg: PublicKey) => {
    const r = await newAcct(LP_ID, ROOT_SZ);
    await send([r.ix, ltv.initRoot(LP_ID, { root: r.kp.publicKey, authority: funder.publicKey, programData: programDataOf(LP_ID), percolator: P, riskProgram: rcProg, feedRelay: FR,
      oracleGuardian: oracle.publicKey, dialAuth: riskAuth.publicKey, feedOwners: [DEC, MOCK_PYTH], exitLane: false })], [r.kp]);
    return r.kp.publicKey;
  };
  const ROOT0 = await mkRoot(RP), ROOT_STOCK = await mkRoot(RCS);
  type VT = { cfg: PublicKey; pda: PublicKey; rc: RCX; M: RM; root: PublicKey };
  const mkVault = async (M: RM, o: { stock?: boolean; lam?: bigint } = {}): Promise<VT> => {
    const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey);
    const rcProg = o.stock ? RCS : RP, root = o.stock ? ROOT_STOCK : ROOT0; const rcx = await mkRc(M.market, pda, rcProg, o.lam ?? 30_000n);
    await send([c.ix, ltv.initVault(LP_ID, { cfg: c.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market: M.market, lpPortfolio: rcx.lp, riskProgram: rcx.prog, riskCfg: rcx.cfg, ltvPda: pda, bump,
      allowOutside: false, cooldown: 150n, floorBps: 2000n, minJunior: 500n * U, juniorOwner: creator.publicKey, root, relayCfg: M.relayCfg })], [c.kp]);
    return { cfg: c.kp.publicKey, pda, rc: rcx, M, root };
  };
  const coreOf = (v: VT) => ({ percolator: P, dex: DEX, lpPortfolio: v.rc.lp, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID });
  const outOf = (v: VT, destTok: PublicKey) => ({ ...coreOf(v), cfg: v.cfg, ltvPda: v.pda, riskProgram: v.rc.prog, riskCfg: v.rc.cfg, rcPda: v.rc.pda, market: v.M.market, destTok });
  const lpOf = async (v: VT) => parsePortfolio(await acct(v.rc.lp));
  const cfgOf = async (v: VT) => parseLtvCfg(await acct(v.cfg));
  const jrDep = (v: VT, amount: bigint) => ltv.depositJunior(LP_ID, { ...coreOf(v), cfg: v.cfg, juniorOwner: creator.publicKey, tok: creatorTok, amount });
  const jrWd = (v: VT, amount: bigint) => ltv.withdrawJunior(LP_ID, { ...outOf(v, creatorTok), juniorOwner: creator.publicKey, amount });
  const refreshLp = (v: VT) => { const ix = refreshLeg(P, { dex: DEX, market: v.M.market, portfolio: v.rc.lp }); LP_REFRESH.set(ix, { portfolio: v.rc.lp, market: v.M.market }); return ix; };
  const srDep = async (v: VT, amount: bigint) => {
    const h = await newAcct(LP_ID, SHARE_SIZE);
    await send([h.ix, ltv.depositSenior(LP_ID, { ...coreOf(v), cfg: v.cfg, holder: h.kp.publicKey, holderSigns: true, depositor: creator.publicKey, depositorTok: creatorTok, amount, market: v.M.market })], [creator, h.kp]);
    return h.kp.publicKey;
  };
  const req = (v: VT, holder: PublicKey, shares: bigint) => ltv.requestRedeem(LP_ID, { cfg: v.cfg, holder, owner: creator.publicKey, lpPortfolio: v.rc.lp, shares });
  const exec = (v: VT, holder: PublicKey) => ltv.execRedeem(LP_ID, { ...outOf(v, creatorTok), holder, owner: creator.publicKey });
  const mkTaker = async (cap: bigint) => {
    const kp = Keypair.generate(); const tok = await tokFor(kp.publicKey, cap); const p = await newAcct(P, PORTFOLIO_SIZE);
    await send([p.ix, initPortfolio(P, { dex: DEX, portfolio: p.kp.publicKey, owner: kp.publicKey }), depositCollateral(P, V, { portfolio: p.kp.publicKey, depositor: kp.publicKey, sourceToken: tok, amount: cap })], [p.kp, kp]);
    return { kp, pfl: p.kp.publicKey, tok };
  };
  type TK = Awaited<ReturnType<typeof mkTaker>>;
  const rcTrade = (v: VT, t: TK, buys: boolean, qty: bigint) => rc.trade(v.rc.prog, { cfg: v.rc.cfg, percolator: P, dex: DEX, market: v.M.market, lpPortfolio: v.rc.lp, rcPda: v.rc.pda, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty });
  const openT = (v: VT, t: TK, buys: boolean, q: bigint) => [refreshLp(v), refreshLeg(P, { dex: DEX, market: v.M.market, portfolio: t.pfl }), rcTrade(v, t, buys, q)];
  const openFirst = (v: VT, t: TK, buys: boolean, q: bigint) => [refreshLp(v), rcTrade(v, t, buys, q)];
  const closeT = (v: VT, t: TK, buys: boolean, q: bigint) => [refreshLp(v), refreshLeg(P, { dex: DEX, market: v.M.market, portfolio: t.pfl }), rcTrade(v, t, buys, q)];
  const rcCounters = async (v: VT) => { const b = await acct(v.rc.cfg); return { rcL: b.readBigUInt64LE(440), rcS: b.readBigUInt64LE(448) }; };
  const lw = async (sig: string) => ((await txLogs(sig)).find((l) => /Program log: 0x9c, /.test(l)) ?? "").replace("Program log: ", "");
  const txOut = async (ixs: TransactionInstruction[], signers: Keypair[]) => { try { const sig = await send(ixs, signers); return { r: "LANDED", g: await lw(sig) }; } catch (e: any) { return { r: String(errCode(e) ?? errText(e).replace(/\s+/g, " ").slice(0, 160)), g: "" }; } };
  const takerLeg = async (v: VT, t: TK) => { const f = parsePortfolio(await acct(t.pfl)); const l = f.legs.find((x: any) => x.market.equals(v.M.market) && x.sideName !== "flat"); return l ? `${l.sideName} ${l.rawBasis}` : "flat"; };
  /** The RC v3 records gate on the LIVE state: W (wLive), V = capital + lockedMm, and the largest withdrawal a with N(V − a) ≥ W. */
  const gateOf = async (v: VT) => {
    const f = await lpOf(v); const m = parseMarket(await acct(v.M.market)); const k = await rcCounters(v);
    const leg = f.legs.find((l: any) => l.market.equals(v.M.market) && l.sideName !== "flat");
    const lpLong = leg?.sideName === "long"; const lpEff = leg ? rc.effCeil(leg.rawBasis, lpLong ? m.oiLong : m.oiShort, lpLong ? m.rawBasisLong : m.rawBasisShort) : 0n;
    const W = rc.wLive(m, lpLong, lpEff, k.rcL, k.rcS); const Vv = f.capital + f.totalLockedMm; const mk = m.markPrice; const lam = v.rc.lam;
    let a = 0n;
    if (W === 0n) a = Vv; else { const mm = lam * 100n; const cMin = (W * mk + mm - 1n) / mm; a = Vv > cMin ? Vv - cMin : 0n;
      while (a > 0n && rc.nCap(Vv - a, lam, mk) < W) a--; while (a < Vv && rc.nCap(Vv - a - 1n, lam, mk) >= W) a++; }
    return { f, m, k, W, V: Vv, mark: mk, aMax: a, lpSide: leg ? `${leg.sideName} ${leg.rawBasis}` : "flat", im: f.totalIm };
  };
  const scen = async (name: string, fn: () => Promise<void>) => { try { await fn(); } catch (e: any) { check(`${name}.SETUP-CRASH`, false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 240)}`); } };
  const gateLog = (g: string, stock: boolean) => stock || /^0x9c, 0x[0-9a-f]+, 0x0, /.test(g);

  // ===================================================================================== A: one-sided at CORE maxOi (Core cap < RC N)
  // junior-only vault $3,000 (N = 90 units at λ 3x, $100); Core maxOi = 45 units. alice opens 45 - 1 atom, then 1 atom (at the cap), then 1 more (Core 114).
  await scen("A", async () => {
    const Q = 45_000_000n; const M = await mkRelayMarket({ maxOi: Q }); const v = await mkVault(M);
    await send([jrDep(v, 3000n * U)], [creator]);
    const alice = await mkTaker(20_000n * U), carol = await mkTaker(20_000n * U);
    const o1 = await code(openFirst(v, alice, true, Q - 1n), [alice.kp]); const o2 = await code(openT(v, alice, true, 1n), [alice.kp]);
    const o3 = await code(openT(v, alice, true, 1n), [alice.kp]); const o4 = await code(openFirst(v, carol, true, 1n), [carol.kp]);
    const mA = parseMarket(await acct(M.market));
    check("A0.outsider-opens-to-core-maxoi", o1 === "LANDED" && o2 === "LANDED" && mA.oiLong === Q && o3 === "114" && o4 === "114",
      `Core maxOi ${Q}: alice RC open Q-1 ${o1}, +1 atom ${o2} (oiLong ${mA.oiLong}, oiShort ${mA.oiShort}); +1 more ${o3}; carol +1 ${o4} (want 114 oiLimitExceeded)`);
    const g = await gateOf(v);
    console.log(`     A state: V ${g.V} W ${g.W} LP ${g.lpSide} IM ${g.im} rcL ${g.k.rcL} rcS ${g.k.rcS} mark ${g.mark} aMax(RC) ${g.aMax} N(V) ${rc.nCap(g.V, 30_000n, g.mark)}`);
    const t0 = await tokBal(creatorTok); const over = await txOut([refreshLp(v), jrWd(v, g.aMax + 1n)], [creator]); const took0 = (await tokBal(creatorTok)) - t0;
    check("A1.junior-at-cap-plus-1-atom-refused", over.r === String(RERR.oiLock) && took0 === 0n, `W ${g.W} (one-sided, LP ${g.lpSide}), V ${g.V}: WithdrawJunior aMax+1 = ${g.aMax + 1n}: ${over.r}, took ${took0} (want ${RERR.oiLock}, 0)`);
    const t1 = await tokBal(creatorTok); const ok = await txOut([refreshLp(v), jrWd(v, g.aMax)], [creator]); const took1 = (await tokBal(creatorTok)) - t1;
    const ga = await gateOf(v);
    check("A2.junior-at-cap-exact-lands", ok.r === "LANDED" && took1 === g.aMax && gateLog(ok.g, false) && rc.nCap(ga.V, 30_000n, ga.mark) >= ga.W,
      `WithdrawJunior aMax = ${g.aMax}: ${ok.r}, took ${took1}, RC log "${ok.g}"; after: V ${ga.V}, N(V) ${rc.nCap(ga.V, 30_000n, ga.mark)} >= W ${ga.W}`);
    await conservation("A2c.conservation");
    const o5 = await code(openT(v, alice, true, 1n), [alice.kp]);
    check("A2d.no-new-open-at-cap-after-withdrawal", o5 !== "LANDED", `alice +1 atom at Core maxOi after the withdrawal: ${o5}`);
    // one outsider close (half), then the boundary again
    const h1 = await code(closeT(v, alice, false, Q / 2n), [alice.kp]);
    check("A3.holder-partial-close-lands-at-the-bound", h1 === "LANDED", `alice closes ${Q / 2n} of ${Q} with the LP at N(V) = W: ${h1}; alice now ${await takerLeg(v, alice)}`);
    const g2 = await gateOf(v);
    const t2 = await tokBal(creatorTok); const over2 = await txOut([refreshLp(v), jrWd(v, g2.aMax + 1n)], [creator]); const took2 = (await tokBal(creatorTok)) - t2;
    check("A4.after-one-close-plus-1-atom-refused", over2.r === String(RERR.oiLock) && took2 === 0n, `W ${g2.W}, V ${g2.V}, IM ${g2.im}: WithdrawJunior ${g2.aMax + 1n}: ${over2.r}, took ${took2}`);
    const t3 = await tokBal(creatorTok); const ok2 = await txOut([refreshLp(v), jrWd(v, g2.aMax)], [creator]); const took3 = (await tokBal(creatorTok)) - t3;
    check("A5.after-one-close-exact-lands", ok2.r === "LANDED" && took3 === g2.aMax && gateLog(ok2.g, false), `WithdrawJunior ${g2.aMax}: ${ok2.r}, took ${took3}, RC log "${ok2.g}"`);
    const h2 = await code(closeT(v, alice, false, Q - Q / 2n), [alice.kp]);
    const g3 = await gateOf(v);
    check("A6.holder-final-close-lands", h2 === "LANDED" && g3.lpSide === "flat" && g3.W === 0n, `alice closes the rest ${Q - Q / 2n}: ${h2}; LP ${g3.lpSide}, W ${g3.W}`);
    const t4 = await tokBal(creatorTok); const full = await txOut([refreshLp(v), jrWd(v, g3.V)], [creator]); const took4 = (await tokBal(creatorTok)) - t4;
    check("A7.creator-full-exit-after-close", full.r === "LANDED" && took4 === g3.V && (await lpOf(v)).capital === 0n, `WithdrawJunior of all V ${g3.V}: ${full.r}, took ${took4}`);
    await conservation("A8.conservation");
  });

  // ===================================================================================== R: one-sided at the RC's N (Core maxOi far above)
  await scen("R", async () => {
    const M = await mkRelayMarket(); const v = await mkVault(M); await send([jrDep(v, 2000n * U)], [creator]);
    const alice = await mkTaker(20_000n * U), carol = await mkTaker(20_000n * U);
    // open with alice up to the live N(V) (each open adds RC income to V, so N moves; iterate until W = N(V))
    let qOpen = 0n; const opens: string[] = [];
    for (let i = 0; i < 5; i++) { const gi = await gateOf(v); const rem = rc.nCap(gi.V, 30_000n, gi.mark) - gi.W; if (rem <= 0n) break;
      const r = await code(qOpen === 0n ? openFirst(v, alice, true, rem) : openT(v, alice, true, rem), [alice.kp]); opens.push(`${rem}: ${r}`); if (r === "LANDED") qOpen += rem; else break; }
    const o2 = await code(openFirst(v, carol, true, 1n), [carol.kp]);
    const g = await gateOf(v);
    check("R0.outsider-opens-to-rc-n", qOpen > 0n && g.W >= rc.nCap(g.V, 30_000n, g.mark) && (o2 === String(RERR.capacityFull) || o2 === String(RERR.lpCapacity)),
      `alice RC opens ${opens.join(", ")} (total ${qOpen}); W ${g.W} vs N(V) ${rc.nCap(g.V, 30_000n, g.mark)}, IM ${g.im}; carol +1 atom: ${o2} (want 1024 / 1031)`);
    const t0 = await tokBal(creatorTok); const over = await txOut([refreshLp(v), jrWd(v, g.aMax + 1n)], [creator]); const took0 = (await tokBal(creatorTok)) - t0;
    check("R1.junior-at-rc-cap-refused", over.r !== "LANDED" && took0 === 0n, `W ${g.W}, V ${g.V}, IM ${g.im}, RC aMax ${g.aMax}: WithdrawJunior ${g.aMax + 1n}: ${over.r} (1029 RC or 1047 junior+IM), took ${took0}`);
    const h = await code(closeT(v, alice, false, qOpen), [alice.kp]); const g2 = await gateOf(v);
    check("R2.holder-close-at-rc-cap-lands", h === "LANDED" && g2.W === 0n, `alice closes ${qOpen}: ${h}; W ${g2.W}, LP ${g2.lpSide}`);
    const t1 = await tokBal(creatorTok); const full = await txOut([refreshLp(v), jrWd(v, g2.V)], [creator]); const took1 = (await tokBal(creatorTok)) - t1;
    check("R3.creator-full-exit", full.r === "LANDED" && took1 === g2.V, `WithdrawJunior all ${g2.V}: ${full.r}, took ${took1}`);
    await conservation("R4.conservation");
  });

  // ===================================================================================== S: creator SENIOR redeem, hedged pair both sides at Core maxOi
  await scen("S", async () => {
    const Q = 93_000_000n; const M = await mkRelayMarket({ maxOi: Q }); const v = await mkVault(M);
    await send([jrDep(v, 1000n * U)], [creator]); const hX = await srDep(v, 1800n * U), hY = await srDep(v, 1800n * U), hZ = await srDep(v, 100n * U);
    const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U), carol = await mkTaker(20_000n * U);
    const oa = await code(openFirst(v, alice, true, Q), [alice.kp]); const ob = await code(openFirst(v, bob, false, Q), [bob.kp]);
    const oc = await code(openFirst(v, carol, true, 1n), [carol.kp]); const od = await code(openFirst(v, carol, false, 1n), [carol.kp]);
    const m0 = parseMarket(await acct(M.market)); const g = await gateOf(v); const c0 = await cfgOf(v);
    check("S0.hedged-pair-at-core-maxoi", oa === "LANDED" && ob === "LANDED" && m0.oiLong === Q && m0.oiShort === Q && g.lpSide === "flat" && oc === "114" && od === "114",
      `maxOi ${Q}: alice long ${oa}, bob short ${ob}; oiLong ${m0.oiLong} oiShort ${m0.oiShort}; LP ${g.lpSide}; W ${g.W}; carol +1 long ${oc} / short ${od} (want 114); V ${g.V} C ${c0.seniorClaim} S ${c0.shares}`);
    // shares whose payout is aMax + 1 (hX) and aMax (hY): payout = floor(sh·min(V, C)/S)
    const shFor = (target: bigint) => { let sh = (target * c0.shares) / (g.V < c0.seniorClaim ? g.V : c0.seniorClaim); while (ltv.payoutOf(sh, g.V, c0.seniorClaim, c0.shares) < target) sh++; while (sh > 0n && ltv.payoutOf(sh - 1n, g.V, c0.seniorClaim, c0.shares) >= target) sh--; return sh; };
    const sx = shFor(g.aMax + 1n), sy = shFor(g.aMax);
    await send([refreshLp(v), req(v, hX, sx), req(v, hY, sy)], [creator]); const tReq = (await slotNow()) + 152n;
    const rx = parseShare(await acct(hX)), ry = parseShare(await acct(hY));
    console.log(`     S state: V ${g.V} W ${g.W} aMax ${g.aMax}; hX req ${sx} sh -> ${rx.reqValue}; hY req ${sy} sh -> ${ry.reqValue}`);
    await waitUntil(tReq);
    const t0 = await tokBal(creatorTok); const ex = await txOut([refreshLp(v), exec(v, hX)], [creator]); const p0 = (await tokBal(creatorTok)) - t0;
    check("S1.senior-at-cap-plus-1-atom-refused", rx.reqValue === g.aMax + 1n && ex.r === String(RERR.oiLock) && p0 === 0n && parseShare(await acct(hX)).reqShares === sx,
      `ExecRedeem payout ${rx.reqValue} (= aMax+1 ${g.aMax + 1n}) with W ${g.W} at Core maxOi: ${ex.r}, paid ${p0}, request kept ${parseShare(await acct(hX)).reqShares === sx}`);
    const t1 = await tokBal(creatorTok); const ey = await txOut([refreshLp(v), exec(v, hY)], [creator]); const p1 = (await tokBal(creatorTok)) - t1;
    const c1 = await cfgOf(v); const g1 = await gateOf(v);
    check("S2.senior-at-cap-exact-lands", ry.reqValue === g.aMax && ey.r === "LANDED" && p1 === g.aMax && gateLog(ey.g, false) && c1.seniorClaim === c0.seniorClaim - ltv.claimOf(sy, c0.seniorClaim, c0.shares) && c1.shares === c0.shares - sy,
      `ExecRedeem payout ${ry.reqValue} (= aMax): ${ey.r}, paid ${p1}, RC log "${ey.g}"; C ${c0.seniorClaim} -> ${c1.seniorClaim}, S ${c0.shares} -> ${c1.shares}; after: V ${g1.V}, N(V) ${rc.nCap(g1.V, 30_000n, g1.mark)} vs W ${g1.W}`);
    await conservation("S2c.conservation");
    // junior at the same bound (no live room left): 1 atom
    const j1 = await txOut([refreshLp(v), jrWd(v, 1n)], [creator]);
    check("S3.junior-1-atom-at-bound-refused", j1.r !== "LANDED", `WithdrawJunior 1 atom with the LP at the RC bound: ${j1.r}`);
    // the holders' closes after the creator's withdrawal landed
    const ca = await code(closeT(v, alice, false, Q), [alice.kp]); const ga = await gateOf(v);
    const cb = await code(closeT(v, bob, true, Q), [bob.kp]); const gb = await gateOf(v);
    check("S4.holders-closes-after-senior-withdrawal-land", ca === "LANDED" && cb === "LANDED" && gb.lpSide === "flat" && gb.W === 0n,
      `alice close ${Q}: ${ca} (LP then ${ga.lpSide}, IM ${ga.im}, V ${ga.V}); bob close ${Q}: ${cb}; LP ${gb.lpSide}, W ${gb.W}`);
    const t2 = await tokBal(creatorTok); const ex2 = await txOut([refreshLp(v), exec(v, hX)], [creator]); const p2 = (await tokBal(creatorTok)) - t2;
    check("S5.refused-senior-lands-once-holders-close", ex2.r === "LANDED" && p2 === rx.reqValue, `ExecRedeem hX ${rx.reqValue}: ${ex2.r}, paid ${p2} (= request)`);
    await conservation("S6.conservation");
  });

  // ===================================================================================== T / G: hedged pair, creator withdraws to the bound, then the mark moves
  // T: tie-tight market (λ 2.5x, im 3990 + fee 10: λ·(im+fee) = 1e8 exactly); G: the standard market (λ 3x, im 3000 + fee 10 = 0.903).
  // The question (I3): are the holders' FULL covered closes refused by Core after an LTV withdrawal that the RC's gate 0 admitted?
  const hedged = async (id: string, o: { tight: boolean; withdraw: boolean; target: bigint | null; stock?: boolean }) => scen(id, async () => {
    const lam = o.tight ? 25_000n : 30_000n; const M = await mkRelayMarket(o.tight ? { imBps: 3990n, tradeFeeBps: 10n } : {});
    const v = await mkVault(M, { lam, stock: o.stock }); await send([jrDep(v, 2000n * U)], [creator]);
    const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
    const X = 20_000_000n;
    const oa = await code(openFirst(v, alice, true, X), [alice.kp]); const ob = await code(openFirst(v, bob, false, X), [bob.kp]);
    const g = await gateOf(v);
    let wd = "none", took = 0n;
    if (o.withdraw) {
      const t0 = await tokBal(creatorTok); const over = await txOut([refreshLp(v), jrWd(v, g.aMax + 1n)], [creator]); const tk0 = (await tokBal(creatorTok)) - t0;
      check(`${id}1.junior-plus-1-atom-refused`, over.r === String(RERR.oiLock) && tk0 === 0n, `${o.stock ? "[stock RC] " : ""}λ ${lam}, hedged ${X}/${X} (${oa}/${ob}), LP ${g.lpSide}, W ${g.W}, V ${g.V}: WithdrawJunior ${g.aMax + 1n}: ${over.r}, took ${tk0}`);
      const t1 = await tokBal(creatorTok); const ok = await txOut([refreshLp(v), jrWd(v, g.aMax)], [creator]); took = (await tokBal(creatorTok)) - t1; wd = ok.r;
      check(`${id}2.junior-exact-bound-lands`, ok.r === "LANDED" && took === g.aMax && gateLog(ok.g, !!o.stock), `WithdrawJunior ${g.aMax}: ${ok.r}, took ${took}, RC log "${ok.g}"`);
    }
    const gw = await gateOf(v); const mk0 = gw.mark;
    let moved = "no move"; if (o.target) { const n = await moveTo(M, o.target); moved = `mark ${mk0} -> ${parseMarket(await acct(M.market)).markPrice} in ${n} relay cranks`; }
    const gm = await gateOf(v);
    const ca = await code(closeT(v, alice, false, X), [alice.kp]); const aAfter = await takerLeg(v, alice); const gA = await gateOf(v);
    const cb = await code(closeT(v, bob, true, X), [bob.kp]); const bAfter = await takerLeg(v, bob); const gB = await gateOf(v);
    check(`${id}3.holders-full-covered-closes-land`, oa === "LANDED" && ob === "LANDED" && ca === "LANDED" && cb === "LANDED",
      `${o.stock ? "[stock RC] " : ""}${o.tight ? "tie-tight (λ 2.5x, im 3990, fee 10)" : "standard (λ 3x, im 3000, fee 10)"}; creator withdrawal ${o.withdraw ? `${wd} ${took}` : "none (control)"}; LP V ${gw.V} for W ${gw.W} (N(V) ${rc.nCap(gw.V, lam, mk0)}); ${moved}, N(V) at new mark ${rc.nCap(gm.V, lam, gm.mark)}; ` +
      `alice full close ${X}: ${ca} (alice ${aAfter}, LP ${gA.lpSide}); bob full close ${X}: ${cb} (bob ${bAfter}, LP ${gB.lpSide})`);
    if (ca !== "LANDED" || cb !== "LANDED") {
      // escape attempt with split covered closes: alice hands off what the LP can carry, bob reduces against the LP (mode 1, no IM), alice closes the rest
      const steps: string[] = []; const qa = (X * 9n) / 10n;
      if (ca !== "LANDED") steps.push(`alice ${qa}: ${await code(closeT(v, alice, false, qa), [alice.kp])}`);
      if (cb !== "LANDED") steps.push(`bob ${X}: ${await code(closeT(v, bob, true, X), [bob.kp])}`);
      const aRest = await takerLeg(v, alice); if (aRest !== "flat") steps.push(`alice rest (${aRest}): ${await code(closeT(v, alice, false, X - qa), [alice.kp])}`);
      const bRest = await takerLeg(v, bob); if (bRest !== "flat") steps.push(`bob rest (${bRest}): ${await code(closeT(v, bob, true, X), [bob.kp])}`);
      const ge = await gateOf(v);
      check(`${id}3e.split-close-escape`, (await takerLeg(v, alice)) === "flat" && (await takerLeg(v, bob)) === "flat",
        `escape by split covered closes: ${steps.join("; ")}; alice ${await takerLeg(v, alice)}, bob ${await takerLeg(v, bob)}, LP ${ge.lpSide}, W ${ge.W}`);
    }
    const gf = await gateOf(v);
    if (gf.W === 0n && gf.V > 0n) {
      const t2 = await tokBal(creatorTok); const full = await txOut([refreshLp(v), jrWd(v, gf.V)], [creator]); const tk2 = (await tokBal(creatorTok)) - t2;
      check(`${id}4.creator-full-exit`, full.r === "LANDED" && tk2 === gf.V, `WithdrawJunior all ${gf.V} (LP ${gf.lpSide}): ${full.r}, took ${tk2}`);
    } else check(`${id}4.creator-full-exit`, false, `not attempted: W ${gf.W}, V ${gf.V}, LP ${gf.lpSide}`);
    await conservation(`${id}5.conservation`);
  });
  await hedged("T0", { tight: true, withdraw: true, target: null });                 // the exact bound, same mark
  await hedged("T", { tight: true, withdraw: true, target: 101_000_000n });          // the exact bound, mark +1%
  await hedged("TC", { tight: true, withdraw: false, target: 101_000_000n });        // control: no LTV withdrawal, same move
  await hedged("Ts", { tight: true, withdraw: true, target: 101_000_000n, stock: true }); // stock RC v3 8feb7658
  await hedged("G", { tight: false, withdraw: true, target: 112_000_000n });         // standard tie (0.903), mark +12%
  await hedged("GC", { tight: false, withdraw: false, target: 112_000_000n });       // control

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ ltv: LP_ID.toBase58(), risk: RP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLTV SELFATTACK6 (A2) E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV SELFATTACK6 (A2) E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
