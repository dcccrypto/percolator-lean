/**
 * Self-attack 4 (lane lean-ltv-fix4, independent attacker). Rows assert the FROZEN GOAL (PROD-017 creator-only: no cfg ever sends gate 1,
 * no outside money enters). A row FAILS where v6 breaks the goal.
 *   SA0    in-place upgrade path: the LTV program id is downgraded to the reviewed v5 ELF b1d0b280, an exit-lane root and two vaults are
 *          written by v5 (the r4 veto configuration), then the id is upgraded back to v6 baaf1a0c (A4 "cfg written by an older ELF").
 *   SA1-3  on v6: outside money into the v5-written cfg (I2), the r4 veto A6 strip (I1/I3), the finding-2 senior lane payout (I1/I3).
 *   P1-P4  property oracle on a v6 creator-only vault: exact payout, S/C bookkeeping, 1-atom deposits, dead-share dust, conservation.
 */
import fs from "node:fs";
import { execFileSync } from "node:child_process";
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


  const lw = async (sig: string) => ((await txLogs(sig)).find((l) => /Program log: 0x9c, /.test(l)) ?? "").replace("Program log: ", "");
  const txOut = async (ixs: TransactionInstruction[], signers: Keypair[]) => { try { const sig = await send(ixs, signers); return { r: "LANDED", g: await lw(sig), sig }; } catch (e: any) { return { r: String(errCode(e) ?? errText(e).replace(/\s+/g, " ").slice(0, 160)), g: "", sig: "" }; } };
  const closeT = (v: VT, t: TK, buys: boolean, q: bigint) => [refreshLp(v), refreshLeg(P, { dex: DEX, market: v.M.market, portfolio: t.pfl }), rcTrade(v, t, buys, q)];
  const fileSha = (so: string) => crypto.createHash("sha256").update(fs.readFileSync(so)).digest("hex");
  const ltvSha = async (len: number) => { const p = await acct(LP_ID); const pd = await acct(new PublicKey(p.subarray(4, 36))); return crypto.createHash("sha256").update(pd.subarray(45, 45 + len)).digest("hex"); };
  // (builder fix: the harness sets HOME, so the v5 ELF path comes from LTV_V5_SO / REAL_HOME)
  const V5_SO = process.env.LTV_V5_SO ?? `${process.env.REAL_HOME}/leanmig/lanes/lean-ltv-fix4/deps/long_tail_vault-v5-b1d0b280.so`, V6_SO = process.env.LTV_SO!;
  const deployLtv = (so: string) => execFileSync(process.env.SOLANA_CLI!, ["program", "deploy", so, "--program-id", `${process.env.KEYS}/ltv-program.json`, "-u", RPC, "-k", `${process.env.HOME}/.config/solana/id.json`], { encoding: "utf8", stdio: ["ignore", "pipe", "pipe"] });

  const r0 = await mkRoot({ rcProg: RP, lane: false }); await send(r0.ixs, [r0.kp]); const ROOT0 = r0.k;

  // ================= SA0 (A4): a root and cfgs written by the reviewed v5 ELF at THIS program id, then an in-place upgrade to v6
  let laneRoot: PublicKey | null = null, VA: VT | null = null, VB: VT | null = null, v5err = "", via = "in-place upgrade";
  try {
    const o = deployLtv(V5_SO); console.log(`     downgrade to v5: ${o.trim().split("\n").pop()}`); await waitUntil((await slotNow()) + 3n);
    const s5 = await ltvSha(fs.statSync(V5_SO).size);
    check("SA0a.program-id-runs-v5", s5 === fileSha(V5_SO), `on-chain LTV ${s5.slice(0, 16)}… vs v5 file ${fileSha(V5_SO).slice(0, 16)}…`);
    const r = await mkRoot({ rcProg: RP, lane: true }); await send(r.ixs, [r.kp]); laneRoot = r.k;
    const MA = await mkRelayMarket(); VA = await mkVault(MA, { root: laneRoot, allowOutside: true });
    const MB = await mkRelayMarket(); VB = await mkVault(MB, { root: laneRoot, allowOutside: true });
    await send([jrDep(VA, 2000n * U)], [creator]); await send([jrDep(VB, 500n * U)], [creator]);
  } catch (e: any) { v5err = errText(e).replace(/\s+/g, " ").slice(0, 200); VA = VB = null; }
  { const o = deployLtv(V6_SO); console.log(`     upgrade back to v6: ${o.trim().split("\n").pop()}`); await waitUntil((await slotNow()) + 3n); }
  { const s6 = await ltvSha(fs.statSync(V6_SO).size);
    check("SA0b.program-id-runs-v6-again", s6 === fileSha(V6_SO), `on-chain LTV ${s6.slice(0, 16)}… vs v6 file ${fileSha(V6_SO).slice(0, 16)}…${v5err ? `; v5 phase FAILED (${v5err}) -> injected fallback` : ""}`); }
  if (!VA || !VB) { // fallback: same bytes a v5 InitVault writes on a lane root (allowOutside 1 @5, exitLane 1 @7), injected into v6-created cfgs
    via = "INJECTED cfg bytes (fallback)";
    const MA = await mkRelayMarket(); VA = await mkVault(MA, { root: ROOT0, allowOutside: false });
    const MB = await mkRelayMarket(); VB = await mkVault(MB, { root: ROOT0, allowOutside: false });
    for (const v of [VA, VB]) { const live = Buffer.from((await acct(v.cfg)) as Buffer); live[5] = 1; live[7] = 1; await setAcctRaw(v.cfg, live, LP_ID); }
    await send([jrDep(VA, 2000n * U)], [creator]); await send([jrDep(VB, 500n * U)], [creator]);
  }
  check("SA0r.state-written-by-the-real-v5-elf", via === "in-place upgrade" && !!laneRoot, `the lane root and cfgs were written by ${via === "in-place upgrade" ? "the v5 ELF b1d0b280 at this program id, then the program was upgraded in place" : via}${v5err ? ` (${v5err})` : ""} (builder row: the evidence must come from real v5 state)`);
  const cA = await cfgOf(VA), cB = await cfgOf(VB);
  console.log(`     [${via}] VA cfg v${cA.version} allowOutside ${cA.allowOutside} exitLane ${cA.exitLane}; VB cfg v${cB.version} allowOutside ${cB.allowOutside} exitLane ${cB.exitLane}`);
  if (laneRoot) { const M = await mkRelayMarket(); const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M.market, pda, RP);
    await expectFail("SA0c.v6-initvault-on-v5-lane-root-refused", [c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, laneRoot, false)], [c.kp], LERR.laneOff, "v6 InitVault on the root v5 wrote with exitLane = 1"); }

  // ================= SA1 (I2): outside money into the v5-written lane cfg, on v6
  let hB: PublicKey, ownerB: Keypair, tokB: PublicKey;
  { const hD = await newAcct(LP_ID, SHARE_SIZE); const t0 = await tokBal(daveTok);
    const depD = ltv.depositSenior(LP_ID, { ...coreOf(VB), cfg: VB.cfg, holder: hD.kp.publicKey, holderSigns: true, depositor: dave.publicKey, depositorTok: daveTok, amount: 1500n * U, market: VB.M.market });
    const rD = await code([refreshLp(VB), hD.ix, depD], [dave, hD.kp]); const spent = t0 - (await tokBal(daveTok));
    check("SA1.v6-refuses-outside-money-into-a-v5-lane-cfg", rD === String(LERR.noExitLane) && spent === 0n,
      `[${via}] VB cfg allowOutside ${cB.allowOutside} exitLane ${cB.exitLane}: dave (not the junior owner) DepositSenior $1500: ${rD}, dave spent ${usd(spent)} (goal I2: refused 1125, nothing moves)`);
    if (rD === "LANDED") { hB = hD.kp.publicKey; ownerB = dave; tokB = daveTok; } else { hB = await srDep(VB, creator, creatorTok, 1500n * U); ownerB = creator; tokB = creatorTok; } }
  await send([req(VB, hB, ownerB, parseShare(await acct(hB)).shares)], [ownerB]); const tReq = (await slotNow()) + 152n;

  // ================= SA2 (I1 / I3, veto A6): the creator strips the LP under two RC holders on the v5-written cfg, on v6
  { const alice = await mkTaker(10_000n * U), bobT = await mkTaker(10_000n * U);
    const v0 = await vOf(VA); const mk = parseMarket(await acct(VA.M.market)).markPrice; const NA = rc.nCap(v0, 30_000n, mk) / 2n;
    const oa = await code([refreshLp(VA), rcTrade(VA, alice, true, NA)], [alice.kp]); const ob = await code([refreshLp(VA), rcTrade(VA, bobT, false, NA)], [bobT.kp]);
    const f0 = await lpOf(VA); const t0 = await tokBal(creatorTok); const s = await txOut([refreshLp(VA), jrWd(VA, f0.capital)], [creator]); const took = (await tokBal(creatorTok)) - t0;
    const ra = await code(closeT(VA, alice, false, NA), [alice.kp]); const rb = await code(closeT(VA, bobT, true, NA), [bobT.kp]);
    check("SA2.v6-no-gate-1-junior-strip-on-a-v5-lane-cfg", oa === "LANDED" && ob === "LANDED" && s.r === String(RERR.oiLock) && took === 0n,
      `[${via}] VA exitLane ${cA.exitLane}, junior $2000, no senior; alice/bob open ${NA} raw each (W = N/2); creator WithdrawJunior of the whole LP ${usd(f0.capital)}: ${s.r}${s.g ? `, RC log "${s.g}"` : ""}, took ${usd(took)} (goal I1: gate 0 -> RC refuses ${RERR.oiLock})`);
    check("SA2b.rc-holders-closes-land", ra === "LANDED" && rb === "LANDED", `alice close: ${ra}; bob close: ${rb} (goal I3)`); }

  // ================= SA3 (I1 / I3, finding 2): senior payout on the v5-written cfg, on v6
  {
    const alice = await mkTaker(10_000n * U), bobT = await mkTaker(10_000n * U);
    const v0 = await vOf(VB); const mk = parseMarket(await acct(VB.M.market)).markPrice; const NB = rc.nCap(v0, 30_000n, mk) / 2n;
    const oa = await code([refreshLp(VB), rcTrade(VB, alice, true, NB)], [alice.kp]); const ob = await code([refreshLp(VB), rcTrade(VB, bobT, false, NB)], [bobT.kp]);
    await waitUntil(tReq);
    const h0 = parseShare(await acct(hB)); const t0 = await tokBal(tokB);
    const s = await txOut([refreshLp(VB), exec(VB, hB, ownerB, tokB)], [ownerB]); const paid = (await tokBal(tokB)) - t0;
    const ra = await code(closeT(VB, alice, false, NB), [alice.kp]); const rb = await code(closeT(VB, bobT, true, NB), [bobT.kp]);
    check("SA3.v6-no-gate-1-senior-payout-on-a-v5-lane-cfg", oa === "LANDED" && ob === "LANDED" && s.r === String(RERR.oiLock) && paid === 0n,
      `[${via}] VB exitLane ${cB.exitLane}; senior (${ownerB === dave ? "dave, outside" : "creator"}) requested ${usd(h0.reqValue)}; alice/bob ${NB} raw each; ExecRedeem: ${s.r}${s.g ? `, RC log "${s.g}"` : ""}, paid ${usd(paid)} (goal I1: gate 0 -> ${RERR.oiLock})`);
    check("SA3b.rc-holders-closes-land", ra === "LANDED" && rb === "LANDED", `alice close: ${ra}; bob close: ${rb} (goal I3)`); }

  // ================= P1-P4 (PROP, A1 1-atom, A5, A6 dust) on a v6 creator-only vault: exact oracle
  { const MP = await mkRelayMarket(); const VP = await mkVault(MP, { root: ROOT0, allowOutside: false });
    await send([jrDep(VP, 1000n * U)], [creator]);
    const h1 = await srDep(VP, creator, creatorTok, 1000n * U); const c1 = await cfgOf(VP); const s1 = parseShare(await acct(h1));
    check("P1a.genesis-exact", c1.shares === 1000n * U && c1.seniorClaim === 1000n * U && s1.shares === 1000n * U - 1000n, `S ${c1.shares} C ${c1.seniorClaim} holder ${s1.shares} (want S = C = 1e9, holder 1e9 - 1000 dead)`);
    const h2 = await srDep(VP, creator, creatorTok, 1n); const c2 = await cfgOf(VP); const s2 = parseShare(await acct(h2));
    const want2 = (1n * c1.shares) / c1.seniorClaim;
    check("P1b.one-atom-deposit-exact", c2.seniorClaim === c1.seniorClaim + 1n && c2.shares === c1.shares + want2 && s2.shares === want2, `1-atom DepositSenior: C ${c2.seniorClaim} S ${c2.shares} holder ${s2.shares} (want floor(1*S/C) = ${want2})`);
    const sh = 333_333_337n; const fR = await lpOf(VP); const vR = fR.capital + fR.totalLockedMm;
    await send([refreshLp(VP), req(VP, h1, creator, sh)], [creator]); const r1 = parseShare(await acct(h1));
    const wantReq = (sh * (vR < c2.seniorClaim ? vR : c2.seniorClaim)) / c2.shares;
    check("P2a.request-value-exact", r1.reqValue === wantReq, `RequestRedeem ${sh} sh: reqValue ${r1.reqValue} (want floor(sh*min(V ${vR},C ${c2.seniorClaim})/S ${c2.shares}) = ${wantReq})`);
    await waitUntil((await slotNow()) + 152n);
    const t0 = await tokBal(creatorTok); const e = await txOut([refreshLp(VP), exec(VP, h1, creator, creatorTok)], [creator]); const paid = (await tokBal(creatorTok)) - t0;
    const ev = e.sig ? ((await txLogs(e.sig)).filter((l) => /^Program log: 0xa5, /.test(l)).pop() ?? "") : ""; const evv = ev.replace("Program log: ", "").split(", ").map((x) => BigInt(x));
    const vLog = evv[4] ?? -1n; const c3 = await cfgOf(VP); const fA = await lpOf(VP);
    const nowV = (sh * (vLog < c2.seniorClaim ? vLog : c2.seniorClaim)) / c2.shares; const wantPay = r1.reqValue < nowV ? r1.reqValue : nowV; const claimRed = (sh * c2.seniorClaim) / c2.shares;
    check("P2b.payout-exact-to-the-atom", e.r === "LANDED" && paid === wantPay && evv[2] === wantPay && fA.capital + fA.totalLockedMm + paid === vLog && /^0x9c, 0x[0-9a-f]+, 0x0, /.test(e.g),
      `ExecRedeem: ${e.r}, paid ${paid} (want min(reqValue ${r1.reqValue}, floor(sh*min(V ${vLog},C)/S) ${nowV}) = ${wantPay}); V_after + pay = ${fA.capital + fA.totalLockedMm + paid} vs logged V ${vLog}; RC log "${e.g}"`);
    check("P2c.books-exact", c3.seniorClaim === c2.seniorClaim - claimRed && c3.shares === c2.shares - sh && c3.cumSeniorPaid === c2.cumSeniorPaid + paid,
      `C ${c2.seniorClaim} -> ${c3.seniorClaim} (want -${claimRed}), S ${c2.shares} -> ${c3.shares} (want -${sh}), cumSeniorPaid +${c3.cumSeniorPaid - c2.cumSeniorPaid}`);
    // drain every live share, then the junior leaves in full: what stays locked (dead-share dust)
    const rest1 = parseShare(await acct(h1)).shares; await send([refreshLp(VP), req(VP, h1, creator, rest1), req(VP, h2, creator, s2.shares)], [creator]);
    await waitUntil((await slotNow()) + 152n);
    const e1 = await code([refreshLp(VP), exec(VP, h1, creator, creatorTok)], [creator]); const e2 = await code([refreshLp(VP), exec(VP, h2, creator, creatorTok)], [creator]);
    const c4 = await cfgOf(VP); const f4 = await lpOf(VP); const v4 = f4.capital + f4.totalLockedMm; const j4 = v4 - (v4 < c4.seniorClaim ? v4 : c4.seniorClaim);
    const tj = await tokBal(creatorTok); const ej = await code([refreshLp(VP), jrWd(VP, j4)], [creator]); const gotJ = (await tokBal(creatorTok)) - tj; const f5 = await lpOf(VP);
    check("P3.all-live-exits-then-junior-full-exit", e1 === "LANDED" && e2 === "LANDED" && c4.shares === 1000n && ej === "LANDED" && gotJ === j4 && f5.capital === c4.seniorClaim,
      `rest of h1: ${e1}; 1-atom holder (${s2.shares} sh): ${e2}; S left ${c4.shares} (dead), C left ${c4.seniorClaim}; junior WithdrawJunior ${j4}: ${ej}, got ${gotJ}; LP capital left ${f5.capital} (= dead claim, A6 dust)`);
    const ex = await code([refreshLp(VP), jrWd(VP, 1n)], [creator]);
    check("P4.no-junior-withdrawal-past-v-minus-c", ex === String(LERR.juniorCover), `1 more atom: ${ex} (want ${LERR.juniorCover})`); }

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ ltv: LP_ID.toBase58(), risk: RP.toBase58(), via, rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLTV SELFATTACK4 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV SELFATTACK4 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
