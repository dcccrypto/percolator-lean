/**
 * Council lean-ltv-r3 regression (lane lean-ltv-fix3): one block per r3 finding, written for the FIXED behaviour (LTV v5) so the
 * behaviour rows go RED on the reviewed LTV 1961ea2c (run it with LTV_ROOT_SIZE=304) and GREEN on v5.
 * Programs: RISK_ID = the RC whose exit lane the "lane" root declares (LTV_EXIT_LANE=1: the RC-LTV-1 fixture, RC v3 + gate byte);
 *           RCSTOCK_ID = stock RC v3 8feb7658 (EXTRA_PROGRAMS="rcstock=..."), pinned by a root with exitLane = 0.
 *   K0-K3  veto 1: an RC-routed hedged pair (LP flat, W = N) cannot refuse a senior exit on the exit lane; the junior keeps the records
 *          gate and waits behind the seniors (no recycle, no headroom race); the RC refuses opens, not exits.
 *   K4     veto 1 on today's RCs: a root with no exit lane takes no outside money (1125); creator-only vaults still work.
 *   K5     residual R30b (stated): only Core's margin on the LP's LIVE leg can hold a senior; the junior is frozen while it does.
 *   K6     R27: a stale-mark exit with an open LP and the junior below IM waits (1126); nothing moves to the junior (self-attack SA3).
 *   K6b    the same when the market is not ACTIVE (WINDDOWN) with a fresh oracle. K6c: permissionless StartWindDown + ClearDeadLeg, then a full exit.
 *   (the junior-covers-IM stale exit at par is findings2 E1)
 *   K2c    the junior takes the exit lane once no live senior share is left (self-attack SA1b). K4d/K4e: legacy cfgs take no outside money.
 *   K7-K8  veto 2 / G1: a Switchboard relay is refused for an allowOutside vault; allowlist slots 1 and 2 both count.
 *   K9-K10 RC-LTV-1: a larger rcfg (header only) is accepted; up to 2 RC extra accounts are forwarded to LpWithdraw, 3 are refused.
 * Env: as ltv-findings2-e2e.ts + RCSTOCK_ID, LTV_EXIT_LANE.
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
  console.log(`ltv findings3 e2e: RPC ${RPC} core ${P.toBase58()} risk ${RP.toBase58()} (exit lane declared: ${LANE}) rcstock ${RCS.toBase58()} ltv ${LP_ID.toBase58()} relay ${FR.toBase58()}`);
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
  { const r = await mkRoot({ rcProg: RP, lane: 2 });
    await expectFail("K0b.root-exit-lane-byte-2-refused", r.ixs, [r.kp], LERR.badParams, "InitRoot with exitLane byte 2 (only 0 / 1 are declarations)"); }
  { const r = await mkRoot({ rcProg: RP, lane: true }); const ix = r.ixs[1];
    const short = new TransactionInstruction({ programId: ix.programId, keys: ix.keys, data: ix.data.subarray(0, 168) });
    let msg = "LANDED"; try { await send([r.ixs[0], short], [r.kp]); } catch (e: any) { msg = errText(e).replace(/\s+/g, " "); }
    const ok = msg.includes(`Program ${LP_ID.toBase58()} failed: invalid instruction data`);
    check("K0c.root-data-without-the-lane-byte-refused", ok, `InitRoot with 168 B of data (the v4 length, no exitLane byte @168): ${ok ? "the LTV refused with InvalidInstructionData" : msg.slice(0, 200)}`); }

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

  // ================= K1-K3 setup (veto 1): bob (senior $1,000) requests; mallory opens an RC-routed hedged pair (LP flat, W = N)
  const MX = await mkRelayMarket(); const VX = await mkVault(MX);
  { const c = await cfgOf(VX); // K0d: InitVault copies the root's lane declaration into the cfg (cfg v3 @7) before any money moves
    check("K0d.vault-on-lane-root-books-cfg-exit-lane", c.version === ltv.CFG_VERSION && c.exitLane === (LANE ? 1 : 0) && c.allowOutside === 1, `cfg version ${c.version}, allowOutside ${c.allowOutside}, exitLane ${c.exitLane} (root exitLane ${LANE})`); }
  await send([jrDep(VX, 2000n * U)], [creator]);
  const bobH = await srDep(VX, bob, bobTok, 1000n * U);
  const carolXH = await srDep(VX, carol, carolTok, 100n * U); // a second live senior: K2 tests the junior's W limit while seniors remain
  await send([req(VX, bobH, bob, parseShare(await acct(bobH)).shares)], [bob]);
  await send([req(VX, carolXH, carol, parseShare(await acct(carolXH)).shares)], [carol]);
  const tReqX = (await slotNow()) + 152n;
  const mA = await mkTaker(10_000n * U), mB = await mkTaker(10_000n * U);
  const vX0 = await vOf(VX); const mkX = parseMarket(await acct(MX.market)).markPrice; const N0 = rc.nCap(vX0, 30_000n, mkX);
  const rA = await code([rcTrade(VX, mA, true, N0)], [mA.kp]);
  const rB = await code([refreshLp(VX), rcTrade(VX, mB, false, N0)], [mB.kp]);
  { const f = await lpOf(VX); const k = await rcCounters(VX); const flat = f.legs.every((l) => l.sideName === "flat");
    check("K1a.hedged-pair-lp-flat-W-eq-N", rA === "LANDED" && rB === "LANDED" && flat && k.rcL >= N0 && k.rcS >= N0,
      `mallory A buys / B sells ${N0 / U} units through RC Trade, LP flat: rcL=${k.rcL} rcS=${k.rcS} (W = N(V=${usd(await vOf(VX))}) = ${N0 / U} units); A ${rA}, B ${rB}`); }
  const vX1 = await vOf(VX);
  // the creator takes the records-gate headroom FIRST (the r3 X3b race): it must not cost bob anything
  { const k = await rcCounters(VX); const w = k.rcL > k.rcS ? k.rcL : k.rcS; const hr = ltv.lpExitHeadroom(vX1, w, 30_000n, mkX, rc.nCap);
    const r = await code([jrWd(VX, hr > 2n * U ? hr - 1n * U : 1n * U)], [creator]);
    check("K1b.creator-takes-records-headroom-first", true, `creator WithdrawJunior headroom-$1 = ${usd(hr - 1n * U)} before bob's exit (records gate, the r3 race): ${r} (informational)`); }
  await waitUntil(tReqX);
  { const h0 = parseShare(await acct(bobH)); const t0 = await tokBal(bobTok); const c0 = await cfgOf(VX);
    const r = await code([refreshLp(VX), exec(VX, bobH, bob, bobTok)], [bob]); const paid = (await tokBal(bobTok)) - t0;
    check("K1.senior-exit-over-hedged-pair-lands", r === "LANDED" && paid === h0.reqValue && h0.reqValue > 990n * U,
      `bob's ExecRedeem of ${usd(h0.reqValue)} with W = N (LP flat), after the creator took the records headroom: ${r}${r === "LANDED" ? `, paid ${usd(paid)}` : ` (want LANDED: the exit lane has no records gate; ${RERR.oiLock} = the r3 veto)`}`);
    const c1 = await cfgOf(VX);
    check("K1c.books-after-lane-exit", r !== "LANDED" || (c1.seniorClaim === c0.seniorClaim - h0.reqShares && c1.shares === c0.shares - h0.reqShares && c1.exitLane === 1),
      `C ${usd(c0.seniorClaim)} -> ${usd(c1.seniorClaim)}, S ${c0.shares} -> ${c1.shares}, cfg.exitLane ${c1.exitLane}`); }
  { const v = await vOf(VX); const c = await cfgOf(VX); const k = await rcCounters(VX);
    const r = await code([refreshLp(VX), jrWd(VX, 1n * U)], [creator]);
    check("K2.junior-keeps-the-records-gate", r === String(RERR.oiLock),
      `after bob left (carol's $100 still live), W ${(k.rcL > k.rcS ? k.rcL : k.rcS) / U} units > N(V ${usd(v)}) = ${rc.nCap(v, 30_000n, mkX) / U}: creator WithdrawJunior $1: ${r} (want ${RERR.oiLock}: the W limit stays on the junior while seniors remain, so the lock fee she earned stays in the LP; C now ${usd(c.seniorClaim)})`); }
  { // K2c (self-attack SA1b): once no live senior share is left the W limit protects nobody: the junior exits on the lane too
    const t0 = await tokBal(carolTok); const rc1 = await code([refreshLp(VX), exec(VX, carolXH, carol, carolTok)], [carol]); const pc = (await tokBal(carolTok)) - t0;
    const c = await cfgOf(VX); const k = await rcCounters(VX); const v = await vOf(VX);
    let r = "LANDED", lw = ""; try { const sig = await send([refreshLp(VX), jrWd(VX, 1n * U)], [creator]); lw = (await txLogs(sig)).find((l) => /Program log: 0x9c, /.test(l)) ?? ""; } catch (e: any) { r = String(errCode(e) ?? errText(e).slice(0, 120)); }
    const lane = /0x9c, 0xf4240, 0x1, /.test(lw);
    check("K2c.junior-takes-the-lane-once-no-live-senior-is-left", rc1 === "LANDED" && pc > 99n * U && c.shares === 1000n && r === "LANDED" && lane,
      `carol exits (${rc1}, paid ${usd(pc)}): S ${c.shares} (dead shares only), W ${(k.rcL > k.rcS ? k.rcL : k.rcS) / U} units > N(V ${usd(v)}) = ${rc.nCap(v, 30_000n, mkX) / U}: creator WithdrawJunior $1: ${r}, RC log "${lw.replace("Program log: ", "")}" (want gate 0x1)`); }
  { const t = await mkTaker(5_000n * U); const r = await code([refreshLp(VX), rcTrade(VX, t, true, 1n * U)], [t.kp]);
    check("K2b.rc-refuses-opens-not-exits", r !== "LANDED" && /^10[23][0-9]$/.test(r), `a new 1-unit RC open while W > N: ${r} (the RC refuses opens; the exit above landed)`); }

  // ================= K4: a root with NO exit lane (today's RCs) takes no outside money
  { const M = await mkRelayMarket(); const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M.market, pda, RCS);
    await expectFail("K4.outside-money-refused-without-exit-lane", [c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, ROOT_STOCK, true)], [c.kp], LERR.noExitLane,
      "allowOutside vault on a root whose RC (stock RC v3) has no exit lane: seniors would sit behind the RC's records gate (r3 veto 1)"); }
  { const M = await mkRelayMarket(); let vS: VT | null = null; let why = "";
    try { vS = await mkVault(M, { root: ROOT_STOCK, rcProg: RCS, allowOutside: false }); } catch (e: any) { why = String(errCode(e) ?? errText(e).slice(0, 100)); }
    const c = vS ? await cfgOf(vS) : null;
    check("K4b.creator-only-vault-without-exit-lane-lands", !!c && c.allowOutside === 0 && c.exitLane === 0, c ? `allowOutside 0, exitLane ${c.exitLane}` : `InitVault refused ${why}`);
    let msg = ""; try { if (c) assertSeniorExitLane(c); } catch (e: any) { msg = String(e.message); }
    check("K4c.client-flags-records-gated-senior-exits", /records/.test(msg), `assertSeniorExitLane: ${msg || "accepted"}`); }
  { // K4d: a v2 / v3 cfg (allowOutside = 1, byte 7 = 0: no exit lane) takes no new outside money after an upgrade to v5
    const M = await mkRelayMarket(); const V4 = await mkVault(M); await send([jrDep(V4, 1000n * U)], [creator]);
    const live = Buffer.from((await acct(V4.cfg)) as Buffer); live[7] = 0; await setAcctRaw(V4.cfg, live, LP_ID);
    const h = await newAcct(LP_ID, SHARE_SIZE);
    const dep = ltv.depositSenior(LP_ID, { ...coreOf(V4), cfg: V4.cfg, holder: h.kp.publicKey, holderSigns: true, depositor: dave.publicKey, depositorTok: daveTok, amount: 100n * U, market: V4.M.market });
    await expectFail("K4d.legacy-cfg-without-lane-refuses-outside-deposits", [refreshLp(V4), h.ix, dep], [dave, h.kp], LERR.noExitLane, "dave's $100 DepositSenior into an allowOutside cfg whose exitLane byte is 0 (a pre-v5 cfg)");
    const hj = await newAcct(LP_ID, SHARE_SIZE);
    const depJ = ltv.depositSenior(LP_ID, { ...coreOf(V4), cfg: V4.cfg, holder: hj.kp.publicKey, holderSigns: true, depositor: creator.publicKey, depositorTok: creatorTok, amount: 100n * U, market: V4.M.market });
    await expectLand("K4e.legacy-cfg-junior-owner-may-still-deposit", [refreshLp(V4), hj.ix, depJ], [creator, hj.kp], "the junior owner's own $100 senior deposit into the same cfg"); }

  // ================= K5 (residual R30b, stated): only Core's margin on the LP's LIVE leg holds a senior; the junior is frozen meanwhile
  const MR = await mkRelayMarket(); const VR = await mkVault(MR);
  await send([jrDep(VR, 600n * U)], [creator]);
  const carolH = await srDep(VR, carol, carolTok, 200n * U), daveH = await srDep(VR, dave, daveTok, 800n * U);
  const tR = await mkTaker(10_000n * U);
  await writeSource(MR.src, params.initPrice); await send([crankIx(MR)], []);
  const openR = await code([refreshLp(VR), rcTrade(VR, tR, true, 30n * U)], [tR.kp]);
  await send([req(VR, daveH, dave, parseShare(await acct(daveH)).shares), req(VR, carolH, carol, parseShare(await acct(carolH)).shares)], [dave, carol]);
  const tReqR = (await slotNow()) + 152n;

  // ================= K6 (R27): stale mark, open LP, the junior below the LP's IM: a small senior's exit is priced on V - min(V, IM)
  const MS = await mkRelayMarket({ maxStaleness: 40n }); const VS = await mkVault(MS);
  await send([jrDep(VS, 600n * U)], [creator]);
  const bob2H = await srDep(VS, bob, bobTok, 200n * U), dave2H = await srDep(VS, dave, daveTok, 800n * U);
  const tS = await mkTaker(10_000n * U);
  await writeSource(MS.src, params.initPrice); await send([crankIx(MS)], []);
  const openS = await code([refreshLp(VS), rcTrade(VS, tS, true, 30n * U)], [tS.kp]);
  await send([req(VS, bob2H, bob, parseShare(await acct(bob2H)).shares)], [bob]);
  const tReqS = (await slotNow()) + 152n;
  // K6b (R27, second conjunct): fresh oracle but the market is in WINDDOWN (Core status 1) with the LP open -> same haircut
  const MW = await mkRelayMarket(); const VW = await mkVault(MW);
  await send([jrDep(VW, 600n * U)], [creator]);
  const bob3H = await srDep(VW, bob, bobTok, 200n * U); await srDep(VW, dave, daveTok, 800n * U);
  const tW = await mkTaker(10_000n * U);
  const openW = await code([refreshLp(VW), rcTrade(VW, tW, true, 30n * U)], [tW.kp]);
  await send([req(VW, bob3H, bob, parseShare(await acct(bob3H)).shares)], [bob]);
  const tReqW = (await slotNow()) + 152n;

  // ================= K7/K8 (veto 2, G1): Switchboard relay refused; allowlist slots 1 and 2 count (independent rows)
  const cfgRewrite = async (M: RM, byte: number, val: number) => { const live = Buffer.from((await acct(M.relayCfg)) as Buffer); const was = live[byte]; live[byte] = val; await setAcctRaw(M.relayCfg, live, FR); return was; };
  const tryInit = async (M: RM, root: PublicKey, allowOutside = true, rcProg: PublicKey = RP) => {
    const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M.market, pda, rcProg);
    return { ixs: [c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, root, allowOutside)], kp: c.kp, rcx };
  };
  { const M = await mkRelayMarket(); const was = await cfgRewrite(M, 5, 3); const t = await tryInit(M, ROOT_LANE);
    await expectFail("K7.switchboard-relay-refused-for-outside-vault", t.ixs, [t.kp], LERR.badSource, `the live relay cfg (sourceType ${was}) rewritten in place to 3 (Switchboard: no feed hash / queue / authority pin): a creator-made feed could price outside money`);
    let msg = ""; try { assertRelayPinned((await acct(M.relayCfg)) as Buffer, ltv.parseRoot(await acct(ROOT_LANE))); } catch (e: any) { msg = String(e.message); }
    check("K7b.client-refuses-switchboard-relay", /Pyth V2/.test(msg), `assertRelayPinned: ${msg.slice(0, 100) || "ACCEPTED"}`); }
  { const rt = await mkRoot({ rcProg: RP, lane: LANE, owners: [DEC, DEC2, MOCK_PYTH] }); await send(rt.ixs, [rt.kp]);
    const M = await mkRelayMarket(); const t = await tryInit(M, rt.k);
    await expectLand("K8a.allowlist-slot-2-owner-lands", t.ixs, [t.kp], "root allowlist [DEC, DEC2, MockPyth]: the relay source owner sits in slot 2"); }
  { const rt = await mkRoot({ rcProg: RP, lane: LANE, owners: [DEC, MOCK_PYTH] }); await send(rt.ixs, [rt.kp]);
    const M = await mkRelayMarket(); const t = await tryInit(M, rt.k);
    await expectLand("K8b.allowlist-slot-1-owner-lands", t.ixs, [t.kp], "root allowlist [DEC, MockPyth]: the relay source owner sits in slot 1"); }
  { const rt = await mkRoot({ rcProg: RP, lane: LANE, owners: [DEC, DEC2, DEC3] }); await send(rt.ixs, [rt.kp]);
    const M = await mkRelayMarket(); const t = await tryInit(M, rt.k);
    await expectFail("K8c.owner-in-no-slot-refused", t.ixs, [t.kp], LERR.badSource, "root allowlist [DEC, DEC2, DEC3] (all three slots used, none is the source owner)"); }

  // ================= K9 (RC-LTV-1 header): an RC cfg larger than RC v3's 464 B (RC v7b 504, v8 536) is read by its header only
  { const M = await mkRelayMarket(); const t = await tryInit(M, ROOT_LANE);
    await send([t.ixs[0]], [t.kp]);
    const live = Buffer.from((await acct(t.rcx.cfg)) as Buffer); await setAcctRaw(t.rcx.cfg, Buffer.concat([live, Buffer.alloc(72)]), t.rcx.prog);
    await expectLand("K9.rc-cfg-536-bytes-accepted-by-header", [t.ixs[1]], [t.kp], `InitVault on an RC cfg of ${live.length + 72} B (the live RC v3 cfg + 72 zero bytes: the RC v8 size): only the RC-LTV-1 header is read`); }

  { const M = await mkRelayMarket(); const t = await tryInit(M, ROOT_LANE);
    await send([t.ixs[0]], [t.kp]);
    const live = Buffer.from((await acct(t.rcx.cfg)) as Buffer); await setAcctRaw(t.rcx.cfg, live.subarray(0, 199), t.rcx.prog);
    let msg = "LANDED"; try { await send([t.ixs[1]], [t.kp]); } catch (e: any) { msg = errText(e).replace(/\s+/g, " "); }
    const ok = msg.includes(`Program ${LP_ID.toBase58()} failed: invalid account data for instruction`);
    check("K9b.rc-cfg-shorter-than-the-header-refused", ok, `InitVault on an RC cfg of 199 B (< RC_HDR_MIN 200 = lpAuth@168 + 32): ${ok ? "the LTV refused with InvalidAccountData" : msg.slice(0, 220)} (want: Program <ltv> failed: invalid account data for instruction)`); }

  // ----- after the cooldowns: K5, K6, K10
  await waitUntil(tReqR > tReqS ? tReqR : tReqS);
  { const f = await lpOf(VR); const v = f.capital + f.totalLockedMm; const h = parseShare(await acct(daveH)); const hr = exitLaneHeadroom(f);
    check("K5a.setup-lp-open-im-above-junior", openR === "LANDED" && f.totalIm > v - (await cfgOf(VR)).seniorClaim, `LP short 30 units: Core IM ${usd(f.totalIm)} > junior ${usd(v - (await cfgOf(VR)).seniorClaim)} (V ${usd(v)}); exit-lane headroom ${usd(hr)}; dave wants ${usd(h.reqValue)}`);
    const r = await code([refreshLp(VR), exec(VR, daveH, dave, daveTok)], [dave]);
    check("K5.senior-held-only-by-core-margin-on-live-leg", h.reqValue > hr && r === "107", `dave's ExecRedeem ${usd(h.reqValue)} > Core headroom ${usd(hr)} (V - IM): ${r} (want 107 = Core insufficientMargin: the LP's own open leg, not RC records; residual R30b)`);
    const rj = await code([refreshLp(VR), jrWd(VR, 1n * U)], [creator]);
    check("K5b.junior-frozen-while-a-senior-is-blocked", rj === String(LERR.juniorCover), `creator WithdrawJunior $1 while dave is blocked: ${rj} (want ${LERR.juniorCover}; theorem junior_frozen_while_senior_blocked)`);
    const hc = parseShare(await acct(carolH)); const t0 = await tokBal(carolTok);
    const rc2 = await code([refreshLp(VR), exec(VR, carolH, carol, carolTok)], [carol]); const paid = (await tokBal(carolTok)) - t0;
    check("K5c.exit-within-core-headroom-lands", rc2 === "LANDED" && paid === hc.reqValue, `carol's ExecRedeem ${usd(hc.reqValue)} <= headroom ${usd(hr)}: ${rc2}, paid ${usd(paid)}`);
    const rcl = await code([refreshLp(VR), refreshLeg(P, { dex: DEX, market: MR.market, portfolio: tR.pfl }), rcTrade(VR, tR, false, 30n * U)], [tR.kp]);
    const t1 = await tokBal(daveTok); const rd = await code([refreshLp(VR), exec(VR, daveH, dave, daveTok)], [dave]); const pd = (await tokBal(daveTok)) - t1;
    check("K5d.lp-flat-again-the-held-senior-exits", rcl === "LANDED" && rd === "LANDED" && pd === h.reqValue, `the taker closes (LP flat: ${rcl}); dave's ExecRedeem: ${rd}, paid ${usd(pd)}`); }
  { const f = await lpOf(VS); const v = f.capital + f.totalLockedMm; const c = await cfgOf(VS); const h = parseShare(await acct(bob2H)); const mS = parseMarket(await acct(MS.market));
    const age = BigInt(await slotNow()) - BigInt(mS.lastOracleSlot); const j0 = v - c.seniorClaim;
    const t0 = await tokBal(bobTok); const r = await code([refreshLp(VS), exec(VS, bob2H, bob, bobTok)], [bob]); const paid = (await tokBal(bobTok)) - t0;
    const c1 = await cfgOf(VS); const h1 = parseShare(await acct(bob2H));
    check("K6.stale-exit-waits-when-the-junior-is-below-im", openS === "LANDED" && age > 40n && r === String(LERR.staleHold) && paid === 0n && h1.reqShares === h.reqShares && c1.seniorClaim === c.seniorClaim,
      `oracle age ${age} > 40, LP open (IM ${usd(f.totalIm)} > junior ${usd(j0)}, V ${usd(v)}, C ${usd(c.seniorClaim)}): bob's ExecRedeem ${r} (want ${LERR.staleHold}); paid ${usd(paid)}, request kept (${h1.reqShares} shares), C unchanged: no haircut can move to the junior (self-attack SA3)`); }
  { // K6c: the permissionless escape: anyone winds the stale market down and clears the LP's leg; the LP is flat and bob exits in full
    const rw = await code([startWindDown(P, { market: MS.market })], []); const st = parseMarket(await acct(MS.market)).status;
    const rcl = await code([clearDeadLeg(P, { dex: DEX, market: MS.market, portfolio: VS.rc.lp })], []); const f = await lpOf(VS);
    const flat = f.legs.every((l) => l.sideName === "flat"); const h = parseShare(await acct(bob2H));
    const t0 = await tokBal(bobTok); const r = await code([refreshLp(VS), exec(VS, bob2H, bob, bobTok)], [bob]); const paid = (await tokBal(bobTok)) - t0;
    check("K6c.escape-winddown-cleardeadleg-then-full-exit", rw === "LANDED" && st === 1 && rcl === "LANDED" && flat && r === "LANDED" && paid === h.reqValue,
      `StartWindDown by an unrelated fee payer: ${rw} (status ${st}); ClearDeadLeg on the LP leg: ${rcl} (LP flat ${flat}, IM ${usd(f.totalIm)}); bob's ExecRedeem ${r}, paid ${usd(paid)} = request ${usd(h.reqValue)}`); }
  await waitUntil(tReqW);
  { await writeSource(MW.src, params.initPrice); await send([crankIx(MW)], []); await send([refreshLp(VW)], []);
    const live = Buffer.from((await acct(MW.market)) as Buffer); const st0 = live[4]; live[4] = 1; await setAcctRaw(MW.market, live, P); // Core STATUS_WINDDOWN
    const f = await lpOf(VW); const v = f.capital + f.totalLockedMm; const c = await cfgOf(VW); const mW = parseMarket(await acct(MW.market));
    const age = BigInt(await slotNow()) - BigInt(mW.lastOracleSlot);
    // Core RefreshLeg is allowed in WINDDOWN (TradeAndLiqOps:85)
    const t0 = await tokBal(bobTok); const r = await code([refreshLp(VW), exec(VW, bob3H, bob, bobTok)], [bob]);
    const paid = (await tokBal(bobTok)) - t0;
    const back = Buffer.from((await acct(MW.market)) as Buffer); back[4] = st0; await setAcctRaw(MW.market, back, P);
    check("K6b.winddown-exit-waits-when-the-junior-is-below-im", openW === "LANDED" && st0 === 0 && age <= 40n && r === String(LERR.staleHold) && paid === 0n,
      `market status ${st0} -> 1 (WINDDOWN), oracle age ${age} (fresh), LP open (IM ${usd(f.totalIm)}, V ${usd(v)}, C ${usd(c.seniorClaim)}): bob's ExecRedeem ${r} (want ${LERR.staleHold}), paid ${usd(paid)}`); }
  // K10: RC extras forwarded (the fixture logs the account count it received), 3 extras refused
  { const MF = await mkRelayMarket(); const VF = await mkVault(MF); await send([jrDep(VF, 1000n * U)], [creator]);
    const hF = await srDep(VF, carol, carolTok, 100n * U); await srDep(VF, dave, daveTok, 100n * U); // dave stays live: K10c/e test the junior's records gate
    await send([req(VF, hF, carol, parseShare(await acct(hF)).shares)], [carol]); await waitUntil((await slotNow()) + 152n);
    const ex = [Keypair.generate().publicKey, Keypair.generate().publicKey].map((pubkey) => ({ pubkey, isSigner: false, isWritable: false }));
    { const base = exec(VF, hF, carol, carolTok);
      const three = new TransactionInstruction({ programId: base.programId, data: base.data, keys: [...base.keys, ...ex, { pubkey: Keypair.generate().publicKey, isSigner: false, isWritable: false }] });
      let msg = "LANDED"; try { await send([refreshLp(VF), three], [carol]); } catch (e: any) { msg = errText(e).replace(/\s+/g, " "); }
      const ok = /invalid instruction data/i.test(msg) && msg.includes(`Program ${LP_ID.toBase58()} failed: invalid instruction data`);
      check("K10b.three-rc-extras-refused", ok, `ExecRedeem with 3 RC extra accounts (RC-LTV-1 allows at most 2; n = 18 > 17): ${ok ? "the LTV refused with InvalidInstructionData" : msg.slice(0, 220)} (want: Program <ltv> failed: invalid instruction data)`); }
    const sig = await expectLand("K10.two-rc-extras-forwarded", [refreshLp(VF), exec(VF, hF, carol, carolTok, ex)], [carol], "ExecRedeem with 2 RC extra accounts");
    if (sig) { const logs = await txLogs(sig); const lw = logs.find((l) => /Program log: 0x9c, /.test(l)) ?? "";
      const seen = /0x9c, 0x[0-9a-f]+, 0x1, 0x([0-9a-f]+), 0x0/.exec(lw);
      check("K10a.rc-received-13-accounts-on-the-lane", LANE ? (!!seen && parseInt(seen[1], 16) === 13) : true, LANE ? `RC LpWithdraw log "${lw.replace("Program log: ", "")}": ${seen ? parseInt(seen[1], 16) + " accounts (11 fixed + 2 forwarded), gate 1" : "no exit-lane log (gate byte not sent / extras not forwarded)"}` : "no exit lane declared: n/a"); }

    // K10c / K10d: the junior forwards the same <= 2 RC extras, always on the records gate (gate 0)
    { const base = jrWd(VF, 1n * U);
      const three = new TransactionInstruction({ programId: base.programId, data: base.data, keys: [...base.keys, ...ex, { pubkey: Keypair.generate().publicKey, isSigner: false, isWritable: false }] });
      let msg = "LANDED"; try { await send([refreshLp(VF), three], [creator]); } catch (e: any) { msg = errText(e).replace(/\s+/g, " "); }
      const ok = msg.includes(`Program ${LP_ID.toBase58()} failed: invalid instruction data`);
      check("K10d.junior-three-rc-extras-refused", ok, `WithdrawJunior with 3 RC extra accounts (n = 17 > 16): ${ok ? "the LTV refused with InvalidInstructionData" : msg.slice(0, 220)}`); }
    { const sigJ = await expectLand("K10c.junior-two-rc-extras-forwarded", [refreshLp(VF), jrWd(VF, 1n * U, ex)], [creator], "WithdrawJunior $1 with 2 RC extra accounts");
      if (sigJ) { const lw = (await txLogs(sigJ)).find((l) => /Program log: 0x9c, /.test(l)) ?? ""; const seen = /0x9c, 0xf4240, 0x0, 0x([0-9a-f]+), 0x0/.exec(lw);
        check("K10e.junior-rc-received-13-accounts-gate-0", !!seen && parseInt(seen[1], 16) === 13, `RC LpWithdraw log "${lw.replace("Program log: ", "")}": ${seen ? parseInt(seen[1], 16) + " accounts, gate 0 (records; dave's senior share is live)" : "no records-gate count log"}`); } } }

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ ltv: LP_ID.toBase58(), risk: RP.toBase58(), lane: LANE, rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLTV FINDINGS3 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV FINDINGS3 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
