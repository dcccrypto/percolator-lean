/**
 * Self-attack 5 (lane lean-ltv-fix4, round 2, independent attacker). Rows assert the FROZEN GOAL (PROD-017 creator-only); a row FAILS where v6
 * breaks it. Helpers copied from ltv-selfattack4-e2e.ts (working copy).
 *   X0     in-place upgrade: v5 ELF writes an exit-lane root + an allowOutside lane cfg and takes OUTSIDE senior money (dave, carol) under v5;
 *          then the id is upgraded to v6 c3709199.
 *   X1     I2: outside top-up / 1-atom deposit into the legacy lane cfg on v6.
 *   X2-X5  I3/I4 on the legacy cfg: outsider hedged pair (W = N, LP flat) vs the legacy OUTSIDE senior; closes; exact payouts with gate 0.
 *   X6     I1: junior withdrawal on the legacy lane cfg with live == 0 (the exact v5 jGate = 1 condition) -> RC must log gate 0.
 *   X7-X8  A4: re-init of a v5 root / an existing cfg on v6.
 *   X9     A5/PROP: 1-share request boundary on a v6 creator-only vault.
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
  const evRedeem = async (sig: string) => { const ev = sig ? ((await txLogs(sig)).filter((l) => /^Program log: 0xa5, /.test(l)).pop() ?? "") : ""; return ev ? ev.replace("Program log: ", "").split(", ").map((x) => BigInt(x)) : []; };
  const G0 = /^0x9c, 0x[0-9a-f]+, 0x0, /;
  const eve = Keypair.generate(); const eveTok = await tokFor(eve.publicKey, 100n * U);

  const r0 = await mkRoot({ rcProg: RP, lane: false }); await send(r0.ixs, [r0.kp]); const ROOT0 = r0.k;

  // ================= X0: v5 state with outside money, then in-place upgrade to v6
  let laneRoot: { k: PublicKey; kp: Keypair } | null = null, VL: VT | null = null, VLkp: Keypair | null = null, hD: PublicKey | null = null, hC: PublicKey | null = null, v5err = "";
  try {
    const o = deployLtv(V5_SO); console.log(`     downgrade to v5: ${o.trim().split("\n").pop()}`); await waitUntil((await slotNow()) + 3n);
    const s5 = await ltvSha(fs.statSync(V5_SO).size);
    check("X0a.program-id-runs-v5", s5 === fileSha(V5_SO), `on-chain LTV ${s5.slice(0, 16)}… vs v5 file ${fileSha(V5_SO).slice(0, 16)}…`);
    const r = await mkRoot({ rcProg: RP, lane: true }); await send(r.ixs, [r.kp]); laneRoot = { k: r.k, kp: r.kp };
    const M = await mkRelayMarket(); const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M.market, pda, RP);
    await send([c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, r.k, true)], [c.kp]); VL = { cfg: c.kp.publicKey, pda, rc: rcx, M, root: r.k }; VLkp = c.kp;
    await send([jrDep(VL, 2000n * U)], [creator]);
    hD = await srDep(VL, dave, daveTok, 1500n * U); hC = await srDep(VL, carol, carolTok, 500n * U);
    await send([req(VL, hD, dave, parseShare(await acct(hD)).shares)], [dave]);
  } catch (e: any) { v5err = errText(e).replace(/\s+/g, " ").slice(0, 240); }
  const tReqD = (await slotNow()) + 152n;
  { const o = deployLtv(V6_SO); console.log(`     upgrade to v6: ${o.trim().split("\n").pop()}`); await waitUntil((await slotNow()) + 3n); }
  { const s6 = await ltvSha(fs.statSync(V6_SO).size); check("X0b.program-id-runs-v6", s6 === fileSha(V6_SO), `on-chain LTV ${s6.slice(0, 16)}… vs v6 file ${fileSha(V6_SO).slice(0, 16)}…`); }
  check("X0c.v5-state-with-outside-money", !v5err && !!VL && !!hD && !!hC, v5err ? `v5 phase FAILED: ${v5err}` : `v5 wrote lane root + allowOutside lane cfg; dave $1500 and carol $500 outside senior deposits landed under v5; dave requested under v5`);
  if (!VL || !hD || !hC || !laneRoot || !VLkp) throw new Error("v5 phase failed; nothing further is meaningful");
  { const c = await cfgOf(VL); console.log(`     VL cfg v${c.version} allowOutside ${c.allowOutside} exitLane ${c.exitLane} S ${c.shares} C ${c.seniorClaim}`); }

  // ================= X1 (I2): outside money into the legacy lane cfg on v6
  { const t0 = await tokBal(daveTok);
    const top = ltv.depositSenior(LP_ID, { ...coreOf(VL), cfg: VL.cfg, holder: hC, holderSigns: false, depositor: carol.publicKey, depositorTok: carolTok, amount: 100n * U, market: VL.M.market });
    const rT = await code([refreshLp(VL), top], [carol]);
    const h = await newAcct(LP_ID, SHARE_SIZE); const t1 = await tokBal(eveTok);
    const one = ltv.depositSenior(LP_ID, { ...coreOf(VL), cfg: VL.cfg, holder: h.kp.publicKey, holderSigns: true, depositor: eve.publicKey, depositorTok: eveTok, amount: 1n, market: VL.M.market });
    const rE = await code([refreshLp(VL), h.ix, one], [eve, h.kp]); const spentE = t1 - (await tokBal(eveTok)); const spentD = t0 - (await tokBal(daveTok));
    check("X1.no-outside-money-into-legacy-lane-cfg", rT === String(LERR.noExitLane) && rE === String(LERR.noExitLane) && spentE === 0n && spentD === 0n,
      `carol (legacy outside holder) $100 top-up into her v5 holder: ${rT}; eve 1-atom new holder: ${rE}; eve spent ${spentE} (want 1125 / 1125, nothing moves)`); }
  { const hc = await newAcct(LP_ID, SHARE_SIZE); const depC = ltv.depositSenior(LP_ID, { ...coreOf(VL), cfg: VL.cfg, holder: hc.kp.publicKey, holderSigns: true, depositor: creator.publicKey, depositorTok: creatorTok, amount: 100n * U, market: VL.M.market });
    const r = await code([refreshLp(VL), hc.ix, depC], [creator, hc.kp]); check("X1b.creator-still-deposits-on-legacy-cfg", r === "LANDED", `creator $100 senior into the legacy lane cfg: ${r}`);
    if (r === "LANDED") { await send([req(VL, hc.kp.publicKey, creator, parseShare(await acct(hc.kp.publicKey)).shares)], [creator]); }
    (globalThis as any).hCr = r === "LANDED" ? hc.kp.publicKey : null; }
  await send([refreshLp(VL), req(VL, hC, carol, parseShare(await acct(hC)).shares)], [carol]); const tReqC = (await slotNow()) + 152n;

  // ================= X2 (I3 / I4 / goal "the hedged-pair lock reaches only the creator's own capital") on the legacy cfg
  const alice = await mkTaker(10_000n * U), bobT = await mkTaker(10_000n * U);
  const v0 = await vOf(VL); const mk = parseMarket(await acct(VL.M.market)).markPrice; const NA = rc.nCap(v0, 30_000n, mk) / 2n;
  const oa = await code([refreshLp(VL), rcTrade(VL, alice, true, NA)], [alice.kp]); const ob = await code([refreshLp(VL), rcTrade(VL, bobT, false, NA)], [bobT.kp]);
  await waitUntil(tReqD > tReqC ? tReqD : tReqC);
  { const h0 = parseShare(await acct(hD)); const t0 = await tokBal(daveTok); const s = await txOut([refreshLp(VL), exec(VL, hD, dave, daveTok)], [dave]); const paid = (await tokBal(daveTok)) - t0; const f = await lpOf(VL);
    check("X2.legacy-outside-senior-not-held-by-outsider-pair", s.r === "LANDED",
      `outsiders alice/bob open ${NA} raw each through the RC (W = N, LP legs ${f.legs.length}); dave (OUTSIDE senior, deposited + requested under v5) ExecRedeem ${usd(h0.reqValue)}: ${s.r}${s.g ? ` gate log "${s.g}"` : ""}, paid ${usd(paid)} (goal: the r3 hedged-pair lock reaches only the creator's own capital; on v5 this exit took gate 1)`);
    check("X2a.refusal-is-the-records-gate", s.r === String(RERR.oiLock) || s.r === "LANDED", `code ${s.r} (records gate ${RERR.oiLock})`);
    const sj = await txOut([refreshLp(VL), jrWd(VL, f.capital)], [creator]);
    check("X2b.junior-strip-refused", sj.r !== "LANDED", `creator WithdrawJunior whole LP capital ${usd(f.capital)} with RC holders open: ${sj.r}`); }
  { const ra = await code(closeT(VL, alice, false, NA), [alice.kp]); const rb = await code(closeT(VL, bobT, true, NA), [bobT.kp]);
    check("X3.rc-holders-closes-land", oa === "LANDED" && ob === "LANDED" && ra === "LANDED" && rb === "LANDED", `opens ${oa}/${ob}; closes ${ra}/${rb} (I3)`); }

  // ================= X4/X5 (I4 + PROP): exits land after the blocker clears, exact to the atom, gate 0
  for (const [id, h, who, tok] of [["X4.dave", hD, dave, daveTok], ["X5.carol", hC, carol, carolTok]] as const) {
    const c0 = await cfgOf(VL); const h0 = parseShare(await acct(h)); const t0 = await tokBal(tok);
    const e = await txOut([refreshLp(VL), exec(VL, h, who, tok)], [who]); const paid = (await tokBal(tok)) - t0; const evv = await evRedeem(e.sig);
    const vLog = evv[4] ?? -1n; const nowV = (h0.reqShares * (vLog < c0.seniorClaim ? vLog : c0.seniorClaim)) / c0.shares; const want = h0.reqValue < nowV ? h0.reqValue : nowV;
    const claimRed = (h0.reqShares * c0.seniorClaim) / c0.shares; const c1 = await cfgOf(VL); const f1 = await lpOf(VL);
    check(`${id}-exit-exact-gate0`, e.r === "LANDED" && paid === want && evv[2] === want && G0.test(e.g) && c1.seniorClaim === c0.seniorClaim - claimRed && c1.shares === c0.shares - h0.reqShares && f1.capital + f1.totalLockedMm + paid === vLog,
      `ExecRedeem ${e.r}; paid ${paid} want min(req ${h0.reqValue}, floor(${h0.reqShares}*min(V ${vLog},C ${c0.seniorClaim})/S ${c0.shares}) ${nowV}) = ${want}; C -${c0.seniorClaim - c1.seniorClaim} (want ${claimRed}); S -${c0.shares - c1.shares}; RC log "${e.g}"`); }
  { const hCr: PublicKey | null = (globalThis as any).hCr;
    if (hCr) { const r = await txOut([refreshLp(VL), exec(VL, hCr, creator, creatorTok)], [creator]); check("X5b.creator-senior-exit-gate0", r.r === "LANDED" && G0.test(r.g), `${r.r} RC log "${r.g}"`); } }

  // ================= X6 (I1): junior on the legacy lane cfg with live == 0 (v5 would send gate 1 here)
  { const c = await cfgOf(VL); const f = await lpOf(VL); const v = f.capital + f.totalLockedMm; const j = v - (v < c.seniorClaim ? v : c.seniorClaim);
    const half = j - 500n * U; const t0 = await tokBal(creatorTok);
    const s1 = await txOut([refreshLp(VL), jrWd(VL, half)], [creator]); const g1 = (await tokBal(creatorTok)) - t0;
    const c2 = await cfgOf(VL); const f2 = await lpOf(VL); const v2 = f2.capital + f2.totalLockedMm; const j2 = v2 - (v2 < c2.seniorClaim ? v2 : c2.seniorClaim);
    const s2 = await txOut([refreshLp(VL), jrWd(VL, j2)], [creator]); const f3 = await lpOf(VL);
    check("X6.legacy-lane-cfg-junior-live0-takes-gate0", c.shares === 1000n && s1.r === "LANDED" && G0.test(s1.g) && g1 === half && s2.r === "LANDED" && G0.test(s2.g) && f3.capital === c2.seniorClaim,
      `S ${c.shares} (dead only, live 0), exitLane byte ${c.exitLane}; WithdrawJunior ${half}: ${s1.r} RC log "${s1.g}"; rest ${j2}: ${s2.r} RC log "${s2.g}"; LP capital left ${f3.capital} (= dead claim ${c2.seniorClaim})`);
    const ex = await code([refreshLp(VL), jrWd(VL, 1n)], [creator]); check("X6b.no-atom-past-v-minus-c", ex === String(LERR.juniorCover), `1 more atom: ${ex}`); }

  // ================= X7/X8 (A4): re-initialisation on v6
  { const ixR = ltv.initRoot(LP_ID, { root: laneRoot.k, authority: funder.publicKey, programData: programDataOf(LP_ID), percolator: P, riskProgram: RP, feedRelay: FR,
      oracleGuardian: oracle.publicKey, dialAuth: riskAuth.publicKey, feedOwners: [DEC, MOCK_PYTH], exitLane: false });
    const r = await code([ixR], [laneRoot.kp]); const rb = Buffer.from(await acct(laneRoot.k));
    check("X7.v5-lane-root-cannot-be-rewritten", r !== "LANDED" && rb[304] === 1, `v6 InitRoot over the v5 lane root (exitLane 0): ${r}; root exitLane byte still ${rb[304]}`);
    const M = await mkRelayMarket(); const rcx = await mkRc(M.market, VL.pda, RP);
    const r2 = await code([initIx(M, rcx, VL.cfg, VL.pda, (await cfgOf(VL)).bump, ROOT0, false)], [VLkp]); const cb = await cfgOf(VL);
    check("X8.legacy-cfg-cannot-be-reinitialised", r2 !== "LANDED" && cb.exitLane === 1 && cb.allowOutside === 1, `v6 InitVault over the legacy lane cfg on ROOT0: ${r2}; cfg still allowOutside ${cb.allowOutside} exitLane ${cb.exitLane}`); }

  // ================= X9 (A5 / PROP): 1-share request boundary on a v6 creator-only vault
  { const MP = await mkRelayMarket(); const VP = await mkVault(MP, { root: ROOT0, allowOutside: false });
    await send([jrDep(VP, 1000n * U)], [creator]);
    const h1 = await srDep(VP, creator, creatorTok, 1000n * U + 7n); const h2 = await srDep(VP, creator, creatorTok, 3n);
    const c = await cfgOf(VP); const f = await lpOf(VP); const v = f.capital + f.totalLockedMm; const s2 = parseShare(await acct(h2));
    const val1 = (1n * (v < c.seniorClaim ? v : c.seniorClaim)) / c.shares;
    const r = await code([refreshLp(VP), req(VP, h2, creator, 1n)], [creator]); const r1 = parseShare(await acct(h2));
    check("X9.one-share-request-exact", (val1 === 0n ? r === String(LERR.zeroShares) : r === "LANDED" && r1.reqValue === val1),
      `S ${c.shares} C ${c.seniorClaim} V ${v}; 3-atom holder got ${s2.shares} sh; RequestRedeem 1 sh: ${r}, reqValue ${r1.reqValue} (want floor(1*min(V,C)/S) = ${val1}${val1 === 0n ? " -> 1056" : ""})`);
    const rx = await code([refreshLp(VP), req(VP, h1, creator, parseShare(await acct(h1)).shares + 1n)], [creator]);
    check("X9b.over-request-refused", rx === String(LERR.noShares), `request shares+1: ${rx} (want ${LERR.noShares})`); }

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => !x.ok).length;
  console.log(`\nLTV SELFATTACK5 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV SELFATTACK5 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
