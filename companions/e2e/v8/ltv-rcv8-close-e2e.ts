/**
 * LTV v7 on RC v8c: LOW-1 of the pre-review (docs/ltv-spec.md section 1, "RESOLVED and TOMBSTONED"): can the creator still withdraw after a third party CLOSES a RESOLVED market?
 * Core a653dcf never writes status 3, and CloseAccount on a RESOLVED market is any-signer once insurance, insFronted, buffer, realizedPool, rewardAccrued and totalPosPnl are 0.
 * Real ops only (no surfnet_setAccount on the market or the RC): a market with maxStaleness 100 slots and a flat LP, creator junior 2,000 USDC, no trades
 * (so insurance, rewards, buffer, realized pool and totalPosPnl are already 0: no authority has anything to drain; a market that has traded needs the insurance and reward authorities to empty them first),
 * StartWindDown (stale oracle, permissionless), ResolveMarket (permissionless), a control WithdrawJunior at RESOLVED, CloseAccount by an unrelated signer, then WithdrawJunior again.
 * Row RV (LOW-8): RC cfg version byte 4 (RC v7b's real byte) is refused 1129 at InitVault and at withdrawal (the byte is rewritten with surfnet_setAccount; RX uses real ops only).
 * v8d (LOW-1 fix: RC LpWithdraw closed branch + LTV lock reads a closed market as RESOLVED; docs/risk-spec-2.11.md "Closed market (v8d)", docs/ltv-spec.md R30k):
 *  RX5b the creator withdraws everything after a stranger's close; RC (RC LpWithdraw by a plain lpAuth key after the close: LP and both receivers,
 *  a substitute market refused, rxHeld kept); RS (close and withdraw in ONE transaction, RC and LTV); RR (a new market re-created at the closed key);
 *  RLC (live-market control: the unchanged path, real ops); RSUB (substitute account at another key refused on a live market);
 *  RF (CHEAT, surfnet_setAccount: rcLong forced to 1, then the bound market account rewritten with one identity fact changed: owner, size, magic, dex, marketId).
 * Local surfpool only. Env: OUT_JSON.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, marketParamsProblem, startWindDown, resolveMarket, closeAccount } from "../../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE } from "../../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../../work/percolator-cli-local/src/lean/pyth.js";
import { mockPythBytes, clusterClock, MOCK_PYTH } from "../../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import * as rc from "../../client/risk.js";
import { RC_CFG_SIZE, deriveRcPda, Dials, RERR, parseRiskCfg } from "../../client/risk.js";
import * as rx from "../../client/risk-exit.js";
import { exitWithSplitFallback } from "../../client/risk-exit-fallback.js";
import * as ltv from "../../client/ltv.js";
import { LTV_CFG_SIZE, ROOT_SIZE, deriveLtvPda, parseLtvCfg, programDataOf } from "../../client/ltv.js";
import { RELAY_CFG_SIZE, SOURCE_PYTH_V2, initRelay, crank as relayCrank, deriveRelayPda, initRoot, registerSource, derivePushFeed } from "../../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!), LP_ID = new PublicKey(process.env.LTV_ID!), FR = new PublicKey(process.env.FEEDRELAY_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const U = 1_000_000n;
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
const MOCK_PUSH = Keypair.generate().publicKey, relayRegistrar = Keypair.generate();
let nextShard = 1, relayRegCount = 0;
const only = (process.env.SCEN ?? "").split(",").filter(Boolean);
const want = (id: string) => !only.length || only.includes(id);

type Row = { id: string; ok: boolean | null; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const info = (id: string, detail: string) => { rows.push({ id, ok: null, detail }); console.log(`info ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
const errCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
const code = async (ixs: TransactionInstruction[], signers: Keypair[]) => { try { await send(ixs, signers); return "LANDED"; } catch (e: any) { return String(errCode(e) ?? errText(e).replace(/\s+/g, " ").slice(0, 160)); } };
/** Simulate (no state change): "LANDED" or the custom error code / error text. */
async function sim(ixs: TransactionInstruction[], signers: Keypair[]) {
  const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs);
  tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  tx.sign(funder, ...signers.filter((x) => !x.publicKey.equals(funder.publicKey)));
  const r = await conn.simulateTransaction(tx);
  if (r.value.err === null) return "LANDED";
  const m = /custom program error: 0x([0-9a-f]+)/i.exec((r.value.logs ?? []).join(" ")); return m ? String(parseInt(m[1], 16)) : `ERR ${JSON.stringify(r.value.err)}`;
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
async function waitUntil(slot: bigint) { while ((await slotNow()) < slot) await new Promise((r) => setTimeout(r, 300)); }
async function writeSource(src: PublicKey, priceE6: bigint, owner: PublicKey = MOCK_PYTH) {
  const { slot, unixTs } = await clusterClock(conn);
  const data = mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n });
  const pad = Buffer.concat([data, Buffer.alloc(Math.max(0, 134 - data.length))]);
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [src.toBase58(), { lamports: 2_000_000, data: pad.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}
const usd = (x: bigint) => `${x / U}.${String((x < 0n ? -x : x) % U).padStart(6, "0").slice(0, 2)}`;

type Variant = { name: string; im: bigint; mm: bigint; maxMove?: bigint; lam: bigint; lLaunch: bigint; lev: [bigint, bigint, bigint]; desc: string };
const VARS: Record<string, Variant> = {
  S: { name: "standard", im: 3000n, mm: 1500n, lam: 30_000n, lLaunch: 300n, lev: [300n, 320n, 333n], desc: "λ 3x, im 3000, fee 10 (λ·(im+fee) = 0.903e8)" },
  T: { name: "tie-tight", im: 3990n, mm: 1500n, lam: 25_000n, lLaunch: 200n, lev: [200n, 220n, 250n], desc: "λ 2.5x, im 3990, fee 10 (λ·(im+fee) = 1e8)" },
  M: { name: "max-leverage", im: 1000n, mm: 600n, maxMove: 100n, lam: 99_000n, lLaunch: 300n, lev: [300n, 320n, 333n], desc: "λ 9.9x, im 1000, fee 10 (λ·(im+fee) = 0.9999e8)" },
};
// scenario table: id, variant, mark move %, control?
const SCENS: { id: string; v: string; pct: bigint; control: boolean }[] = [
  ["S0", "S", 0n, false], ["S12", "S", 12n, false], ["S12C", "S", 12n, true], ["S20", "S", 20n, false], ["S20C", "S", 20n, true],
  ["S25", "S", 25n, false], ["S25C", "S", 25n, true], ["S30", "S", 30n, false],
  ["S160", "S", 160n, false], ["S160C", "S", 160n, true], ["S200", "S", 200n, false],
  ["T1", "T", 1n, false], ["T1C", "T", 1n, true], ["T12", "T", 12n, false], ["T20", "T", 20n, false], ["T20C", "T", 20n, true], ["T25", "T", 25n, false],
  ["M12", "M", 12n, false], ["M20", "M", 20n, false], ["M20C", "M", 20n, true], ["M25", "M", 25n, false],
].map(([id, v, pct, control]) => ({ id: id as string, v: v as string, pct: pct as bigint, control: control as boolean }));

async function main() {
  console.log(`ltv-on-rc-v8 e2e: RPC ${RPC} core ${P.toBase58()} risk ${RP.toBase58()} ltv ${LP_ID.toBase58()} relay ${FR.toBase58()}`);
  {
    const sha = (b: Buffer, n: number) => crypto.createHash("sha256").update(b.subarray(45, 45 + n)).digest("hex");
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const wantLen = Number(process.env.CORE_LEN ?? 0); const h = sha(pdd, wantLen);
    check("C0.core-hash", h === process.env.CORE_SHA, `on-chain Core sha256 ${h.slice(0, 16)}… (${process.env.CORE_LABEL}) ${h === process.env.CORE_SHA ? "==" : "!="} pinned`);
    for (const [nm, id, so] of [["risk", RP, process.env.RISK_SO!], ["ltv", LP_ID, process.env.LTV_SO!], ["feedrelay", FR, process.env.FEED_RELAY_SO!]] as const) {
      const p = await acct(id); const pd = await acct(new PublicKey(p.subarray(4, 36))); const local = fs.readFileSync(so);
      const hh = sha(pd, local.length); const hl = crypto.createHash("sha256").update(local).digest("hex");
      check(`C0.${nm}-hash`, hh === hl, `${nm} ELF on chain sha256 ${hh} (${local.length} B) ${hh === hl ? "==" : "!="} file`);
    }
  }
  await conservation("C1.conservation-start");

  const [creator, oracle, riskAuth, riskKey] = Array.from({ length: 4 }, () => Keypair.generate());
  const tokFor = async (owner: PublicKey, amt = 0n) => { await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: owner, lamports: 20_000_000 })], []); const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const creatorTok = await tokFor(creator.publicKey, 200_000_000n * U);
  const funderTok = await tokFor(funder.publicKey, 1_000_000n * U);

  await send([initRoot(FR, { authority: funder.publicKey, registrar: relayRegistrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })], []);
  type RM = { market: PublicKey; relayCfg: PublicKey; src: PublicKey; pda: PublicKey; kp: Keypair };
  // M4b: InitRisk is authorised by the market's immutable rewardRecipient: the funder (the InitRisk payer)
  const mpOf = (vr: Variant, stale: bigint) => ({ initPrice: 100_000_000n, imBps: vr.im, mmBps: vr.mm, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: vr.maxMove ?? 150n, maxOi: 10_000_000_000n, maxStaleness: stale, minMm: 1_000_000n, rewardRecipient: funder.publicKey });
  const mkRelayMarket = async (vr: Variant, stale = 9000n): Promise<RM> => {
    const mp = mpOf(vr, stale);
    const prob = marketParamsProblem(mp as any); if (prob) throw new Error(`market params: ${prob}`);
    const rcfg = await newAcct(FR, RELAY_CFG_SIZE), m = await newAcct(P, MARKET_SIZE);
    const shard = nextShard++; const [srcKey, srcBump] = derivePushFeed(MOCK_PUSH, shard, FEED_ID);
    const [pda, bump] = deriveRelayPda(FR, rcfg.kp.publicKey);
    await writeSource(srcKey, mp.initPrice);
    const rootIdx = relayRegCount; await send([registerSource(FR, { registrar: relayRegistrar.publicKey, source: srcKey, sourceType: SOURCE_PYTH_V2, shard, bump: srcBump })], [relayRegistrar]); relayRegCount++;
    await send([rcfg.ix, m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: pda, params: mp }),
      initRelay(FR, { cfg: rcfg.kp.publicKey, percolator: P, source: srcKey, guardian: oracle.publicKey, feedOrMarket: m.kp.publicKey,
        params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: 60n, maxConfBps: 50n, feedId: FEED_ID, pdaBump: bump, ewmaAlphaBps: 5000n, ewmaMaxDevBps: 500n, multBps: 0n, minFundDt: 1n, rootIdx } })], [rcfg.kp, m.kp]);
    return { market: m.kp.publicKey, relayCfg: rcfg.kp.publicKey, src: srcKey, pda, kp: m.kp };
  };
  const crankIx = (M: RM) => relayCrank(FR, { cfg: M.relayCfg, market: M.market, source: M.src, relayPda: M.pda, percolator: P });
  const moveTo = async (M: RM, target: bigint) => {
    for (let i = 0; i < 250; i++) {
      const mk = parseMarket(await acct(M.market)).markPrice; if (mk === target) return i;
      await writeSource(M.src, target); await send([crankIx(M)], []); await waitUntil((await slotNow()) + 1n);
    }
    throw new Error(`mark did not reach ${target}`);
  };
  const dials = (lpAuth: PublicKey, vr: Variant): Dials => ({
    lambdaBps: vr.lam, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: vr.lLaunch,
    thr: [1_000_000_000n, 10_000_000_000n, 100_000_000_000n], lev: vr.lev, epochSlots: 9_000n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1, riskAuth: riskAuth.publicKey, lpAuth, riskKey: riskKey.publicKey });
  type RCX = { cfg: PublicKey; lp: PublicKey; rxL: PublicKey; rxS: PublicKey; pda: PublicKey; lam: bigint };
  const mkRc = async (market: PublicKey, lpAuth: PublicKey, vr: Variant): Promise<RCX> => {
    const cfg = await newAcct(RP, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE), xl = await newAcct(P, PORTFOLIO_SIZE), xs = await newAcct(P, PORTFOLIO_SIZE);
    const [pda, bump] = deriveRcPda(RP, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(RP, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: pda, bump, dials: dials(lpAuth, vr) })], [cfg.kp, lp.kp]);
    await send([xl.ix, xs.ix, rc.initRx(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, rx: xl.kp.publicKey, rcPda: pda, long: true }),
      rc.initRx(RP, { cfg: cfg.kp.publicKey, percolator: P, dex: DEX, rx: xs.kp.publicKey, rcPda: pda, long: false })], [xl.kp, xs.kp]);
    await send([xl.kp.publicKey, xs.kp.publicKey].map((k) => depositCollateral(P, V, { portfolio: k, depositor: funder.publicKey, sourceToken: funderTok, amount: 5n * U })), []);
    return { cfg: cfg.kp.publicKey, lp: lp.kp.publicKey, rxL: xl.kp.publicKey, rxS: xs.kp.publicKey, pda, lam: vr.lam };
  };
  const DEC = Keypair.generate().publicKey;
  const mkRoot = async () => {
    const r = await newAcct(LP_ID, ROOT_SIZE);
    await send([r.ix, ltv.initRoot(LP_ID, { root: r.kp.publicKey, authority: funder.publicKey, programData: programDataOf(LP_ID), percolator: P, riskProgram: RP, feedRelay: FR,
      oracleGuardian: oracle.publicKey, dialAuth: riskAuth.publicKey, feedOwners: [DEC, MOCK_PYTH], exitLane: false })], [r.kp]);
    return r.kp.publicKey;
  };
  const ROOT = await mkRoot();
  type VT = { cfg: PublicKey; pda: PublicKey; rc: RCX; M: RM };
  const mkVault = async (M: RM, vr: Variant): Promise<VT> => {
    const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey);
    const rcx = await mkRc(M.market, pda, vr);
    await send([c.ix, ltv.initVault(LP_ID, { cfg: c.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market: M.market, lpPortfolio: rcx.lp, riskProgram: RP, riskCfg: rcx.cfg, ltvPda: pda, bump,
      allowOutside: false, cooldown: 150n, floorBps: 2000n, minJunior: 500n * U, juniorOwner: creator.publicKey, root: ROOT, relayCfg: M.relayCfg })], [c.kp]);
    return { cfg: c.kp.publicKey, pda, rc: rcx, M };
  };
  const coreOf = (v: VT) => ({ percolator: P, dex: DEX, lpPortfolio: v.rc.lp, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID });
  const outOf = (v: VT, destTok: PublicKey) => ({ ...coreOf(v), cfg: v.cfg, ltvPda: v.pda, riskProgram: RP, riskCfg: v.rc.cfg, rcPda: v.rc.pda, market: v.M.market, destTok });
  const lpOf = async (v: VT) => parsePortfolio(await acct(v.rc.lp));
  const legIn = async (pfl: PublicKey, mk: PublicKey) => parsePortfolio(await acct(pfl)).legs.find((l: any) => l.market.equals(mk) && l.sideName !== "flat" && l.rawBasis > 0n);
  const jrDep = (v: VT, amount: bigint) => ltv.depositJunior(LP_ID, { ...coreOf(v), cfg: v.cfg, juniorOwner: creator.publicKey, tok: creatorTok, amount });
  const refreshHeld = async (v: VT) => { const out: TransactionInstruction[] = []; for (const k of [v.rc.lp, v.rc.rxL, v.rc.rxS]) if (await legIn(k, v.M.market)) out.push(refreshLeg(P, { dex: DEX, market: v.M.market, portfolio: k })); return out; };
  // the RC v8 LpWithdraw takes rxL, rxS after its 11 fixed accounts; the LTV forwards them verbatim (RC-LTV-1)
  const jrWd = async (v: VT, amount: bigint) => [...(await refreshHeld(v)), ltv.withdrawJunior(LP_ID, { ...outOf(v, creatorTok), juniorOwner: creator.publicKey, amount,
    rcExtras: [{ pubkey: v.rc.rxL, isSigner: false, isWritable: true }, { pubkey: v.rc.rxS, isSigner: false, isWritable: true }] })];
  const mkTaker = async (cap: bigint) => {
    const kp = Keypair.generate(); const tok = await tokFor(kp.publicKey, cap); const p = await newAcct(P, PORTFOLIO_SIZE);
    await send([p.ix, initPortfolio(P, { dex: DEX, portfolio: p.kp.publicKey, owner: kp.publicKey }), depositCollateral(P, V, { portfolio: p.kp.publicKey, depositor: kp.publicKey, sourceToken: tok, amount: cap })], [p.kp, kp]);
    return { kp, pfl: p.kp.publicKey, tok };
  };
  type TK = Awaited<ReturnType<typeof mkTaker>>;
  const acctsOf = (v: VT) => ({ cfg: v.rc.cfg, percolator: P, dex: DEX, market: v.M.market, lpPortfolio: v.rc.lp, rxLong: v.rc.rxL, rxShort: v.rc.rxS, rcPda: v.rc.pda });
  const open = (v: VT, t: TK, buys: boolean, qty: bigint) => rc.trade(RP, { ...acctsOf(v), takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty });
  /** the product's exit path: client/risk-exit.ts buildExit (qty default = the whole leg) */
  const exitIxs = (v: VT, t: TK, qty?: bigint) => rx.buildExit(conn, { ...acctsOf(v), program: RP, holderPortfolio: t.pfl, holderOwner: t.kp.publicKey, topUp: { vault: V, sourceToken: t.tok } }, qty);
  const exitCode = async (v: VT, t: TK, qty?: bigint) => { const r = await exitIxs(v, t, qty); if (!r.ixs.length) return "NOLEG"; return code(r.ixs, [t.kp]); };

  // shared helpers for the v8d rows
  const setAcct = async (k: PublicKey, data: Buffer, owner?: PublicKey) => { const info = await conn.getAccountInfo(k, "confirmed"); if (!info) throw new Error("no account");
    const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
      params: [k.toBase58(), { lamports: info.lamports, data: data.toString("hex"), owner: (owner ?? info.owner).toBase58(), executable: false }] }) });
    const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`); };
  const LOCK = String(ltv.LERR.rcRecordsOpen);
  const eve = Keypair.generate(); await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: eve.publicKey, lamports: 20_000_000 })], []);
  const closeIx = (mk: PublicKey) => closeAccount(P, { account: mk, authority: eve.publicKey, destination: eve.publicKey });
  const lpa = Keypair.generate(); const lpaTok = await tokFor(lpa.publicKey);   // lpAuth of the RC-only cfgs (a plain key, so the RC op is called directly)
  const rcWd = (x: RCX, market: PublicKey, amount: bigint, src: 0 | 1 | 2 = 0) => rc.lpWithdraw(RP, { cfg: x.cfg, percolator: P, dex: DEX, lpPortfolio: x.lp, rxLong: x.rxL, rxShort: x.rxS, rcPda: x.pda,
    lpAuth: lpa.publicKey, destTok: lpaTok, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID, market, amount, src });
  const fund = (k: PublicKey, amount: bigint) => depositCollateral(P, V, { portfolio: k, depositor: funder.publicKey, sourceToken: funderTok, amount });
  const capOf = async (k: PublicKey) => parsePortfolio(await acct(k)).capital;
  const st = async (M: RM) => (await acct(M.market))?.[4];
  const resolveNow = async (M: RM) => { const a = await code([startWindDown(P, { market: M.market })], []); const b = await code([resolveMarket(P, { dex: DEX, market: M.market })], []); return `${a}/${b}/status ${await st(M)}`; };
  const vr = VARS.S;
  // markets that will be resolved and closed (maxStaleness 100 slots, never cranked): created first so one wait makes them all stale
  const MX = await mkRelayMarket(vr, 100n), MC = await mkRelayMarket(vr, 100n), MS1 = await mkRelayMarket(vr, 100n), MS2 = await mkRelayMarket(vr, 100n), MR = await mkRelayMarket(vr, 100n);
  const vX = await mkVault(MX, vr), vS2 = await mkVault(MS2, vr), vR = await mkVault(MR, vr);
  const xC = await mkRc(MC.market, lpa.publicKey, vr), xS1 = await mkRc(MS1.market, lpa.publicKey, vr);
  await send([fund(xC.lp, 1_000n * U), fund(xS1.lp, 500n * U)], []);
  for (const v of [vX, vS2, vR]) await send([jrDep(v, 2000n * U)], [creator]);
  const tStale = (await slotNow()) + 130n;

  // RLC / RSUB (live market, real ops): the unchanged LpWithdraw path, and a substitute market account at another key
  if (want("RLC") || want("RSUB")) try {
    const ML = await mkRelayMarket(vr), ML2 = await mkRelayMarket(vr);
    const xL = await mkRc(ML.market, lpa.publicKey, vr); await send([fund(xL.lp, 3_000n * U)], []);
    if (want("RSUB")) {
      const s1 = await code([rcWd(xL, Keypair.generate().publicKey, 1n)], [lpa]);
      check("RSUB1.no-account-at-another-key-refused", s1 === String(RERR.progMismatch), `live bound market, LP flat: LpWithdraw with a nonexistent account as the market: ${s1} (want ${RERR.progMismatch}, checkBoundMkt)`);
      const s2 = await code([rcWd(xL, ML2.market, 1n)], [lpa]);
      check("RSUB2.other-live-market-refused", s2 === String(RERR.bindMismatch), `LpWithdraw with another live Core market of the same dex: ${s2} (want ${RERR.bindMismatch})`);
    }
    if (want("RLC")) {
      const alice = await mkTaker(30_000n * U);
      const tr = await code([rc.trade(RP, { cfg: xL.cfg, percolator: P, dex: DEX, market: ML.market, lpPortfolio: xL.lp, rxLong: xL.rxL, rxShort: xL.rxS, rcPda: xL.pda,
        takerPortfolio: alice.pfl, takerOwner: alice.kp.publicKey, takerBuys: true, qty: 20_000_000n })], [alice.kp]);
      const rcc = parseRiskCfg(await acct(xL.cfg)); const lpLeg = await legIn(xL.lp, ML.market);
      check("RLC1.records-open-lp-open", tr === "LANDED" && rcc.rcLong > 0n && !!lpLeg, `RC trade 20 units: ${tr}; rcLong ${rcc.rcLong}; LP leg ${lpLeg ? lpLeg.sideName : "none"}`);
      const c0 = await capOf(xL.lp); const t0 = await tokBal(lpaTok);
      const w1 = await code([refreshLeg(P, { dex: DEX, market: ML.market, portfolio: xL.lp }), rcWd(xL, ML.market, 1n * U)], [lpa]);
      const c1 = await capOf(xL.lp); const got = (await tokBal(lpaTok)) - t0;
      check("RLC2.live-withdraw-unchanged-path", w1 === "LANDED" && c0 - c1 === 1n * U && got === 1n * U && !!(await legIn(xL.lp, ML.market)), `live market, LP open, records open: LpWithdraw 1 USDC ${w1} (Core with the market in the trail; a closed-branch call has no trail and Core refuses an open leg), capital ${c0} -> ${c1}`);
      const w2 = await code([refreshLeg(P, { dex: DEX, market: ML.market, portfolio: xL.lp }), rcWd(xL, ML.market, c1 - 1n)], [lpa]);
      check("RLC3.live-withdraw-all-refused", w2 !== "LANDED", `live market, LP open: LpWithdraw of all but 1 atom: ${w2} (want refused by Core IM or the RC lock)`);
    }
  } catch (e: any) { check("RLC.SETUP-CRASH", false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 400)}`); }

  // RF (CHEAT, local simnet only): rcLong forced to 1 in the RC cfg, then the bound market account rewritten with ONE identity fact changed
  if (want("RF")) try {
    const MF = await mkRelayMarket(vr); const vF = await mkVault(MF, vr); await send([jrDep(vF, 2000n * U)], [creator]);
    const rcOrig = Buffer.from((await conn.getAccountInfo(vF.rc.cfg, "confirmed"))!.data); const rc1 = Buffer.from(rcOrig); rc1.writeBigUInt64LE(1n, 440); await setAcct(vF.rc.cfg, rc1);
    const mOrig = Buffer.from((await conn.getAccountInfo(MF.market, "confirmed"))!.data);
    const c0 = await code(await jrWd(vF, 1n), [creator]);
    check("RF0.live-records-open-locked", c0 === LOCK, `live bound market, rcLong forced to 1: WithdrawJunior 1 atom ${c0} (want ${LOCK}: the closed rule never fires on a live market)`);
    const kc = await code([rc.crank(RP, { cfg: vF.rc.cfg, market: MF.market, lpPortfolio: vF.rc.lp })], []);
    check("RF0c.crank-control", kc === "LANDED", `RC Crank on the live market: ${kc}`);
    const forged: [string, Buffer, PublicKey][] = [
      ["owner", Buffer.from(mOrig), SystemProgram.programId],
      ["size", Buffer.concat([mOrig, Buffer.alloc(8)]), P],
      ["magic", (() => { const d = Buffer.from(mOrig); d[0] ^= 0xff; return d; })(), P],
      ["dex", (() => { const d = Buffer.from(mOrig); d[16] ^= 0x01; return d; })(), P],
      ["marketid", (() => { const d = Buffer.from(mOrig); d.writeBigUInt64LE(d.readBigUInt64LE(8) + 1000n, 8); return d; })(), P],
    ];
    for (const [nm, d, ow] of forged) {
      await setAcct(MF.market, d, ow);
      const r = await code(await jrWd(vF, 1n), [creator]);
      if (nm === "dex") { const k = await code([rc.crank(RP, { cfg: vF.rc.cfg, market: MF.market, lpPortfolio: vF.rc.lp })], []);
        check("RF.dex-crank-refused", k === String(RERR.bindMismatch), `market account with a foreign dex at the bound key: RC Crank ${k} (want ${RERR.bindMismatch}: checkBoundMkt binds dex)`); }
      await setAcct(MF.market, mOrig, P);
      check(`RF.${nm}-closed-withdraw-lands`, r === "LANDED", `bound market account rewritten (${nm} changed), rcLong 1: WithdrawJunior 1 atom ${r} (want LANDED: not the bound market, so CLOSED on both sides)`);
    }
    await setAcct(vF.rc.cfg, rcOrig);
  } catch (e: any) { check("RF.SETUP-CRASH", false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 400)}`); }

  await waitUntil(tStale);
  // LOW-1: RESOLVED, closed by a third party, then the creator's WithdrawJunior
  if (want("RX")) try {
    const M = MX, v = vX;
    check("RX0.deposit", (await capOf(v.rc.lp)) === 2000n * U, "creator junior deposit 2,000 on the short-staleness market");
    const w1 = await code([startWindDown(P, { market: M.market })], []);
    check("RX1.start-winddown", w1 === "LANDED" && (await st(M)) === 1, `StartWindDown (permissionless, stale oracle): ${w1}; status byte ${await st(M)} (want 1 WINDDOWN)`);
    const rs = await code([resolveMarket(P, { dex: DEX, market: M.market })], []);
    check("RX2.resolve", rs === "LANDED" && (await st(M)) === 2, `ResolveMarket (permissionless; OI, raw basis, active legs 0): ${rs}; status byte ${await st(M)} (want 2 RESOLVED)`);
    const mk = parseMarket(await acct(M.market)) as any;
    info("RX2s.market-buckets", `insurance ${mk.insurance} insFronted ${mk.insFronted} buffer ${mk.buffer} realizedPool ${mk.realizedPool} rewardAccrued ${mk.rewardAccrued} totalPosPnl ${mk.totalPosPnl} (CloseAccount needs all 0)`);
    const ctl = await code(await jrWd(v, 100n * U), [creator]);
    check("RX3.control-withdraw-at-resolved", ctl === "LANDED", `creator WithdrawJunior 100 USDC at RESOLVED, market open: ${ctl} (want LANDED)`);
    const lp0 = (await lpOf(v)).capital;
    const cl = await code([closeIx(M.market)], [eve]);
    const mi = await conn.getAccountInfo(M.market, "confirmed");
    check("RX4.third-party-closes-the-market", cl === "LANDED", `CloseAccount(market) signed by an unrelated key: ${cl}; market account afterwards: ${mi ? `${mi.data.length} B owner ${mi.owner.toBase58().slice(0, 8)} lamports ${mi.lamports}` : "gone"}`);
    const simLogs = async (ixs: TransactionInstruction[], signers: Keypair[]) => { const tx = new Transaction().add(ComputeBudgetProgram.setComputeUnitLimit({ units: 1_400_000 }), ...ixs); tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
      tx.sign(funder, ...signers.filter((x) => !x.publicKey.equals(funder.publicKey))); const r = await conn.simulateTransaction(tx); return `${JSON.stringify(r.value.err)} | ${(r.value.logs ?? []).join(" ; ").replace(/Program ([1-9A-HJ-NP-Za-km-z]{4})[1-9A-HJ-NP-Za-km-z]*/g, "Program $1..")}`; };
    info("RX4s.withdraw-logs", `WithdrawJunior 1 atom, simulated: ${await simLogs(await jrWd(v, 1n), [creator])}`);
    const t0 = await tokBal(creatorTok);
    const j1 = await code(await jrWd(v, 1n), [creator]); const rest = (await lpOf(v)).capital; const j2 = await code(await jrWd(v, rest), [creator]);
    const lp1 = (await lpOf(v)).capital; const got = (await tokBal(creatorTok)) - t0;
    info("RX5.creator-withdraw-after-close", `WithdrawJunior 1 atom: ${j1}; the rest (${rest}): ${j2}; LP capital in Core ${lp0} before, ${lp1} after; creator received ${got}`);
    check("RX5b.creator-withdraws-all-after-close", j1 === "LANDED" && j2 === "LANDED" && lp1 === 0n && got === lp0 && lp0 > 0n, `after a stranger's close the creator takes all ${lp0} atoms ("${j1}" / "${j2}"), LP left ${lp1}, received ${got} (v8d: nothing stranded)`);
  } catch (e: any) { check("RX.SETUP-CRASH", false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 400)}`); }

  // RC (real ops; RH rows CHEAT rxHeldL): RC LpWithdraw by lpAuth after a stranger's close, LP and both receivers
  if (want("RC")) try {
    const rr = await resolveNow(MC); const cl = await code([closeIx(MC.market)], [eve]); const gone = !(await conn.getAccountInfo(MC.market, "confirmed"));
    check("RC0.resolved-and-closed", cl === "LANDED" && gone, `StartWindDown/Resolve ${rr}; CloseAccount by a stranger ${cl}; market account ${gone ? "gone" : "still there"}`);
    const ML3 = await mkRelayMarket(vr);
    const s1 = await code([rcWd(xC, ML3.market, 1n)], [lpa]);
    check("RC1.substitute-after-close-refused", s1 === String(RERR.bindMismatch), `bound market closed; LpWithdraw naming another live market: ${s1} (want ${RERR.bindMismatch}: the closed rule needs the cfg's market key)`);
    const t0 = await tokBal(lpaTok); const c0 = await capOf(xC.lp);
    const w = await code([rcWd(xC, MC.market, c0, 0)], [lpa]); const got = (await tokBal(lpaTok)) - t0; const c1 = await capOf(xC.lp);
    check("RC2.lp-withdraw-all-after-close", w === "LANDED" && c1 === 0n && got === c0 && c0 === 1_000n * U, `LpWithdraw (src 0) of all ${c0} after the close: ${w}; LP left ${c1}, lpAuth received ${got}`);
    const rcOrig = Buffer.from((await conn.getAccountInfo(xC.cfg, "confirmed"))!.data); const h = Buffer.from(rcOrig); h.writeBigUInt64LE(3n * U, 536); await setAcct(xC.cfg, h);
    const rl0 = await capOf(xC.rxL);
    const r1 = await code([rcWd(xC, MC.market, rl0, 1)], [lpa]);
    check("RC3.rx-held-kept-after-close", r1 === String(RERR.rxIm), `CHEAT rxHeldL = 3 USDC: LpWithdraw (src 1) of all ${rl0} from RX_L: ${r1} (want ${RERR.rxIm}: holder top-ups stay)`);
    const r2 = await code([rcWd(xC, MC.market, rl0 - 3n * U, 1)], [lpa]); const rl1 = await capOf(xC.rxL);
    check("RC4.rx-long-withdraw-above-held", r2 === "LANDED" && rl1 === 3n * U, `LpWithdraw (src 1) of ${rl0 - 3n * U}: ${r2}; RX_L left ${rl1} (= rxHeldL)`);
    const rs0 = await capOf(xC.rxS); const r3 = await code([rcWd(xC, MC.market, rs0, 2)], [lpa]); const rs1 = await capOf(xC.rxS);
    check("RC5.rx-short-withdraw-all-after-close", r3 === "LANDED" && rs1 === 0n && rs0 > 0n, `LpWithdraw (src 2) of all ${rs0} from RX_S (rxHeldS 0): ${r3}; left ${rs1}`);
  } catch (e: any) { check("RC.SETUP-CRASH", false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 400)}`); }

  // RS (real ops): CloseAccount and the withdrawal in ONE transaction (the market is a zeroed MAGIC_CLOSED tombstone, still Core-owned, when the withdrawal runs)
  if (want("RS")) try {
    const a = await resolveNow(MS1), b = await resolveNow(MS2);
    const t0 = await tokBal(lpaTok); const c0 = await capOf(xS1.lp);
    const r1 = await code([closeIx(MS1.market), rcWd(xS1, MS1.market, c0, 0)], [eve, lpa]); const got = (await tokBal(lpaTok)) - t0;
    check("RS1.rc-close-then-withdraw-same-tx", r1 === "LANDED" && got === c0 && (await capOf(xS1.lp)) === 0n && !(await conn.getAccountInfo(MS1.market, "confirmed")), `${a}; [CloseAccount, LpWithdraw ${c0}] in one tx: ${r1}; received ${got}`);
    const t1 = await tokBal(creatorTok); const c1 = await capOf(vS2.rc.lp);
    const r2 = await code([closeIx(MS2.market), ...(await jrWd(vS2, c1))], [eve, creator]); const got2 = (await tokBal(creatorTok)) - t1;
    check("RS2.ltv-close-then-withdraw-same-tx", r2 === "LANDED" && got2 === c1 && (await capOf(vS2.rc.lp)) === 0n, `${b}; [CloseAccount, WithdrawJunior ${c1}] in one tx: ${r2}; creator received ${got2}`);
  } catch (e: any) { check("RS.SETUP-CRASH", false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 400)}`); }

  // RR (real ops): the market keypair re-creates a market at the closed key (same dex, new marketId), then the creator withdraws
  if (want("RR")) try {
    const mid0 = parseMarket(await acct(MR.market)).marketId;
    const a = await resolveNow(MR); const cl = await code([closeIx(MR.market)], [eve]);
    const re = await code([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: MR.kp.publicKey, lamports: await rentFor(MARKET_SIZE), space: MARKET_SIZE, programId: P }),
      createMarket(P, { dex: DEX, market: MR.market, mint: MINT, oracleAuth: Keypair.generate().publicKey, params: mpOf(vr, 9000n) as any })], [MR.kp]);
    const m2 = parseMarket(await acct(MR.market));
    check("RR1.market-recreated-at-key", cl === "LANDED" && re === "LANDED" && m2.marketId !== mid0 && m2.dex.equals(DEX) && m2.status === 0, `${a}; close ${cl}; re-create at the same key ${re}: marketId ${mid0} -> ${m2.marketId}, same dex, status ${m2.statusName}`);
    const t0 = await tokBal(creatorTok); const c0 = await capOf(vR.rc.lp);
    const r = await code(await jrWd(vR, c0), [creator]); const got = (await tokBal(creatorTok)) - t0;
    check("RR2.withdraw-all-on-recreated-key", r === "LANDED" && got === c0 && (await capOf(vR.rc.lp)) === 0n, `WithdrawJunior of all ${c0} with the re-created market at the bound key: ${r}; received ${got} (a different marketId is CLOSED for both)`);
  } catch (e: any) { check("RR.SETUP-CRASH", false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 400)}`); }

  // RV (pre-review LOW-8): RC v7b wrote version byte 4 (git bbc62df8 CFG_VERSION := 4); the main suite's RL1 tests 2, 3, 5, 7. Cheat (local simnet only): surfnet_setAccount rewrites the RC cfg version byte.
  if (want("RV")) try {
    const M0 = await mkRelayMarket(vr); const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M0.market, pda, vr);
    const good = Buffer.from((await conn.getAccountInfo(rcx.cfg, "confirmed"))!.data); const bad = Buffer.from(good); bad[7] = 4; await setAcct(rcx.cfg, bad);
    const initIx = ltv.initVault(LP_ID, { cfg: c.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market: M0.market, lpPortfolio: rcx.lp, riskProgram: RP, riskCfg: rcx.cfg, ltvPda: pda, bump,
      allowOutside: false, cooldown: 150n, floorBps: 2000n, minJunior: 500n * U, juniorOwner: creator.publicKey, root: ROOT, relayCfg: M0.relayCfg });
    const r4 = await code([c.ix, initIx], [c.kp]);
    check("RV1.initvault-refuses-rc-version-4-v7b", r4 === String(ltv.LERR.rcVersion), `RC cfg version byte 4 (RC v7b's real byte; original byte ${good[7]}): InitVault ${r4} (want ${ltv.LERR.rcVersion})`);
    await setAcct(rcx.cfg, good);
    const v = await mkVault(await mkRelayMarket(vr), vr); await send([jrDep(v, 2000n * U)], [creator]);
    const rcData = Buffer.from((await conn.getAccountInfo(v.rc.cfg, "confirmed"))!.data); const b2 = Buffer.from(rcData); b2[7] = 4; await setAcct(v.rc.cfg, b2);
    const jw = await code(await jrWd(v, 1n), [creator]); await setAcct(v.rc.cfg, rcData);
    check("RV2.withdraw-refuses-rc-version-4", jw === String(ltv.LERR.rcVersion), `version byte 4 set after InitVault: WithdrawJunior ${jw} (want ${ltv.LERR.rcVersion}); byte restored`);
    const jok = await code(await jrWd(v, 1n), [creator]);
    check("RV3.restored-version-withdraw-lands", jok === "LANDED", `version byte back to 6, no record open: WithdrawJunior 1 atom ${jok}`);
  } catch (e: any) { check("RV.SETUP-CRASH", false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 400)}`); }

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => x.ok === false).length, ok = rows.filter((x) => x.ok === true).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ ltv: LP_ID.toBase58(), risk: RP.toBase58(), rows, passed: ok, failed }, null, 1));
  console.log(`\nLTV-CLOSE E2E: ${ok} ok / ${failed} failed / ${rows.filter((x) => x.ok === null).length} info`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV-CLOSE E2E: ${rows.filter((x) => x.ok === true).length} ok / ${rows.filter((x) => x.ok === false).length + 1} failed (fatal)`); process.exit(1); });
