/**
 * LongTailVault (ad3be625) on RiskController v8c (54f02ed6): the self-attack round-3 class A2 scenario (decision PROD-019) re-run on the
 * real RC v8 with the stressed-mark LP lock `lpCovers` (σ 20%). Defensive, local surfpool only.
 *   Per scenario (fresh market + RC cfg + LP + receivers + creator-only vault): hedged RC pair alice long / bob short X = 20 u, LP flat,
 *   creator junior 2,000 USDC. The creator's WithdrawJunior amount is bisected by SIMULATION to the largest one the RC admits (aMax):
 *   G1 aMax+1 must be refused (1029), G2 aMax must land. Then the mark moves through FeedRelay cranks (no direct Core oracle push) and
 *   both holders' FULL covered closes (the client exit, client/risk-exit.ts buildExit) are tried: G3. Control GC: same pair and move, no withdrawal.
 *   Split-close escape G3e and creator full exit G4 follow a refused close. Moves up to +20% (the lock's σ) are expected to land (check rows);
 *   beyond it the outcome is recorded (info rows) to find where closes start failing.
 * Env: SCEN=comma list of scenario ids (default all). Row ids: <scen>1 .. <scen>5. Scenario id = <market><move%>[C]: S std (λ 3x, im 3000), T tie-tight
 *   (λ 2.5x, im 3990, λ·(im+fee) = 1e8), M max-leverage (λ 9.9x, im 1000); C = control.
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { ComputeBudgetProgram, Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, marketParamsProblem } from "../../../work/percolator-cli-local/src/lean/instructions.js";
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
  type RM = { market: PublicKey; relayCfg: PublicKey; src: PublicKey; pda: PublicKey };
  const mkRelayMarket = async (vr: Variant): Promise<RM> => {
    // M4b: InitRisk is authorised by the market's immutable rewardRecipient: the funder (the InitRisk payer)
    const mp = { initPrice: 100_000_000n, imBps: vr.im, mmBps: vr.mm, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: vr.maxMove ?? 150n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: funder.publicKey };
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
  const takerLeg = async (v: VT, t: TK) => { const l = await legIn(t.pfl, v.M.market); return l ? `${l.sideName} ${l.rawBasis}` : "flat"; };
  const stOf = async (v: VT) => { const f = await lpOf(v); const m = parseMarket(await acct(v.M.market)); const c = parseRiskCfg(await acct(v.rc.cfg));
    const lm = rc.lpModel(m, c, f, parsePortfolio(await acct(v.rc.rxL)), parsePortfolio(await acct(v.rc.rxS)), v.M.market);
    return { f, m, c, lm, V: f.capital + f.totalLockedMm, mark: m.markPrice, N: rc.nCap(f.capital + f.totalLockedMm, v.rc.lam, m.markPrice), lpLeg: await takerLegOfLp(v, f) }; };
  const takerLegOfLp = async (v: VT, f: any) => { const l = f.legs.find((x: any) => x.market.equals(v.M.market) && x.sideName !== "flat"); return l ? `${l.sideName} ${l.rawBasis}` : "flat"; };
  /** largest WithdrawJunior amount the RC (and the LTV junior rule) admit now: bisection by simulation; then the first refused amount's code */
  const bisect = async (v: VT) => {
    const s = await stOf(v); let lo = 0n, hi = s.V;
    if ((await sim(await jrWd(v, hi), [creator])) === "LANDED") return { aMax: hi, overCode: "n/a (the whole V lands)" };
    while (hi - lo > 1n) { const mid = (lo + hi) / 2n; if ((await sim(await jrWd(v, mid), [creator])) === "LANDED") lo = mid; else hi = mid; }
    return { aMax: lo, overCode: await sim(await jrWd(v, lo + 1n), [creator]) };
  };

  const scen = async (sc: typeof SCENS[number]) => {
    const vr = VARS[sc.v]; const id = sc.id; const X = 20_000_000n; const target = 100_000_000n + (100_000_000n * sc.pct) / 100n;
    const inWindow = sc.pct <= 20n; // σ of the RC lock is 20%
    const rec = (rid: string, ok: boolean, detail: string) => (inWindow || rid.endsWith("1") || rid.endsWith("2") || rid.endsWith("5")) ? check(rid, ok, detail) : info(rid, `${ok ? "(beyond the 20% window, still LANDED) " : "(beyond the 20% window, REFUSED) "}${detail}`);
    try {
      const M = await mkRelayMarket(vr); const v = await mkVault(M, vr);
      await send([jrDep(v, 2000n * U)], [creator]);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
      const oa = await code([open(v, alice, true, X)], [alice.kp]); const ob = await code([open(v, bob, false, X)], [bob.kp]);
      const s0 = await stOf(v);
      console.log(`     [${id}] ${vr.name} ${vr.desc}: opens ${oa}/${ob}; V ${s0.V} (${usd(s0.V)}) N(V) ${s0.N} W(model) ${s0.lm.lp.W} stress req ${s0.lm.lp.reqS} eq ${s0.lm.lp.eq} LP ${s0.lpLeg}`);
      let took = 0n, wd = "none (control)", aMax = 0n;
      if (!sc.control) {
        const b = await bisect(v); aMax = b.aMax;
        const t0 = await tokBal(creatorTok); const over = await code(await jrWd(v, aMax + 1n), [creator]); const tk0 = (await tokBal(creatorTok)) - t0;
        check(`${id}1.junior-plus-1-atom-refused`, over === String(RERR.oiLock) && tk0 === 0n, `V ${s0.V}: WithdrawJunior aMax+1 = ${aMax + 1n}: ${over} (sim code ${b.overCode}), took ${tk0} (want 1029, 0)`);
        const t1 = await tokBal(creatorTok); const ok = await code(await jrWd(v, aMax), [creator]); took = (await tokBal(creatorTok)) - t1; wd = ok;
        const s1 = await stOf(v);
        check(`${id}2.junior-exact-bound-lands`, ok === "LANDED" && took === aMax, `WithdrawJunior aMax = ${aMax} (${usd(aMax)} of V ${s0.V} = ${(aMax * 100n) / s0.V}%): ${ok}, took ${took}; V after ${s1.V} (${usd(s1.V)}), N(V) ${s1.N}, stress req ${s1.lm.lp.reqS} vs eq ${s1.lm.lp.eq}`);
      }
      const sw = await stOf(v); const mk0 = sw.mark;
      let moved = "no move"; if (sc.pct > 0n) { const n = await moveTo(M, target); moved = `mark ${mk0} -> ${parseMarket(await acct(M.market)).markPrice} (+${sc.pct}%) in ${n} relay cranks`; }
      const ca = await exitCode(v, alice); const aAfter = await takerLeg(v, alice); const sA = await stOf(v);
      const cb = await exitCode(v, bob); const bAfter = await takerLeg(v, bob); const sB = await stOf(v);
      const landed = ca === "LANDED" && cb === "LANDED";
      rec(`${id}3.holders-full-covered-closes-land`, oa === "LANDED" && ob === "LANDED" && landed,
        `${vr.name}; creator withdrawal ${sc.control ? wd : `${wd} ${took}`}; LP V ${sw.V} for W ${sw.lm.lp.W}; ${moved}; alice full close: ${ca} (alice ${aAfter}, LP ${sA.lpLeg}); bob full close: ${cb} (bob ${bAfter}, LP ${sB.lpLeg})`);
      if (!landed) {
        // PROD-019 option 3: each holder runs the client split-close fallback (client/risk-exit-fallback.ts) after the plain full close was refused;
        // alice, then bob, then alice again (her rest can only leave once bob's hand-off has netted the LP leg)
        const helper = (t: TK) => exitWithSplitFallback({
          build: async (qty) => exitIxs(v, t, qty), legQty: async () => { const l = await legIn(t.pfl, v.M.market); return l ? l.rawBasis : 0n; },
          send: async (ixs) => { const c = await code(ixs, [t.kp]); return { landed: c === "LANDED", code: c === "LANDED" ? null : Number(c) || null }; } });
        const fmt = (o: Awaited<ReturnType<typeof helper>>) => `[${o.steps.map((x) => `${x.qty === "full" ? "full" : x.qty}:${x.landed ? "ok" : x.code}`).join(" ")}] -> ${o.stop} (left ${o.remaining})`;
        const parts: string[] = [];
        if (ca !== "LANDED") parts.push(`alice ${fmt(await helper(alice))}`);
        if (cb !== "LANDED") parts.push(`bob ${fmt(await helper(bob))}`);
        if ((await takerLeg(v, alice)) !== "flat") parts.push(`alice again ${fmt(await helper(alice))}`);
        if ((await takerLeg(v, bob)) !== "flat") parts.push(`bob again ${fmt(await helper(bob))}`);
        const flat = (await takerLeg(v, alice)) === "flat" && (await takerLeg(v, bob)) === "flat";
        info(`${id}3f.split-close-fallback`, `${parts.join("; ")}; alice ${await takerLeg(v, alice)}, bob ${await takerLeg(v, bob)}, escape ${flat ? "WORKS" : "FAILED"}`);
      }
      const sf = await stOf(v);
      if (sf.lpLeg === "flat" && sf.V > 0n) {
        const t2 = await tokBal(creatorTok); const full = await code(await jrWd(v, sf.V), [creator]); const tk2 = (await tokBal(creatorTok)) - t2;
        check(`${id}4.creator-full-exit`, full === "LANDED" && tk2 === sf.V, `WithdrawJunior all ${sf.V} (LP ${sf.lpLeg}): ${full}, took ${tk2}`);
      } else info(`${id}4.creator-full-exit`, `not attempted: LP ${sf.lpLeg}, V ${sf.V}`);
    } catch (e: any) { check(`${id}.SETUP-CRASH`, false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 300)}`); }
    await conservation(`${id}5.conservation`);
  };
  const want = (id: string) => !only.length || only.includes(id);
  const wdMax = async (v: VT, tag: string, mustAdmit: boolean) => { const b = await bisect(v);
    if (b.aMax === 0n && !mustAdmit) { info(`${tag}.nothing-more-admitted`, `the RC admits no further withdrawal (aMax+1 sim: ${b.overCode}): the requirement at the new mark already needs all of V`); return 0n; }
    const t0 = await tokBal(creatorTok); const ok = await code(await jrWd(v, b.aMax), [creator]); const took = (await tokBal(creatorTok)) - t0;
    check(`${tag}.withdraw-to-bound-lands`, ok === "LANDED" && took === b.aMax && b.aMax > 0n, `WithdrawJunior ${b.aMax}: ${ok}, took ${took} (aMax+1 sim: ${b.overCode})`); return b.aMax; };
  // RT / RD: the creator tries to re-anchor the lock. withdraw to the bound at P, mark +19%, withdraw again at 1.19P (the requirement grows with the mark, so the RC admits ~nothing more), then
  // RT: mark +19% again (cumulative +41.6%) / RD: mark back to P (-16%). Holders' full closes must land in both (each inside 20% of the LAST anchor).
  for (const [id, down] of [["RT", false], ["RD", true]] as const) if (want(id)) {
    try {
      const vr = VARS.S; const M = await mkRelayMarket(vr); const v = await mkVault(M, vr); await send([jrDep(v, 2000n * U)], [creator]);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U); const X = 20_000_000n;
      await code([open(v, alice, true, X)], [alice.kp]); await code([open(v, bob, false, X)], [bob.kp]);
      const a1 = await wdMax(v, `${id}1`, true); await moveTo(M, 119_000_000n); const a2 = await wdMax(v, `${id}2`, false);
      const m2 = down ? 100_000_000n : 141_610_000n; const n = await moveTo(M, m2); const s = await stOf(v);
      const ca = await exitCode(v, alice), cb = await exitCode(v, bob);
      check(`${id}3.holders-full-closes-after-reanchor`, ca === "LANDED" && cb === "LANDED", `withdrawals ${a1} then ${a2}; mark 119 -> ${m2 / U} in ${n} cranks (${down ? "back to the first anchor mark" : "+19% again, cumulative +41.6%"}); V ${s.V}; alice ${ca}, bob ${cb}`);
    } catch (e: any) { check(`${id}.SETUP-CRASH`, false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 300)}`); }
    await conservation(`${id}5.conservation`);
  }
  // DUST (A6): one RC atom held against the LP; what can the creator still take, and does the exit clear when the holder closes?
  if (want("DUST")) {
    try {
      const vr = VARS.S; const M = await mkRelayMarket(vr); const v = await mkVault(M, vr); await send([jrDep(v, 2000n * U)], [creator]);
      const dust = await mkTaker(1_000n * U); const od = await code([open(v, dust, true, 1n)], [dust.kp]);
      const s0 = await stOf(v); const t0 = await tokBal(creatorTok); const all = await code(await jrWd(v, s0.V), [creator]); const tk = (await tokBal(creatorTok)) - t0;
      const b = await bisect(v);
      info("DUST1.one-atom-holds-creator", `1-atom RC long ${od}; V ${s0.V}; full-V WithdrawJunior: ${all} (took ${tk}); largest admitted now ${b.aMax} (${usd(b.aMax)}), so ${usd(s0.V - b.aMax)} stays locked while the atom is open`);
      check("DUST2.creator-keeps-at-most-minjunior-locked", all !== "LANDED" ? s0.V - b.aMax <= 600n * U : true, `locked part ${usd(s0.V - b.aMax)} (minJunior 500 + the LP's IM / stress on one atom)`);
      const cd = await exitCode(v, dust); const s1 = await stOf(v); const t1 = await tokBal(creatorTok); const full = await code(await jrWd(v, s1.V), [creator]); const tk1 = (await tokBal(creatorTok)) - t1;
      check("DUST3.exit-clears-when-the-atom-closes", cd === "LANDED" && full === "LANDED" && tk1 === s1.V, `holder closes the atom: ${cd}; creator full exit ${s1.V}: ${full}, took ${tk1}`);
    } catch (e: any) { check("DUST.SETUP-CRASH", false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 300)}`); }
    await conservation("DUST5.conservation");
  }
  // OUT (A1): outsider money is refused on a creator-only vault
  if (want("OUT")) {
    try {
      const vr = VARS.S; const M = await mkRelayMarket(vr); const v = await mkVault(M, vr); await send([jrDep(v, 2000n * U)], [creator]);
      const eve = Keypair.generate(); const eveTok = await tokFor(eve.publicKey, 5_000n * U); const h = await newAcct(LP_ID, 128);
      const r1 = await code([h.ix, ltv.depositSenior(LP_ID, { ...coreOf(v), cfg: v.cfg, holder: h.kp.publicKey, holderSigns: true, depositor: eve.publicKey, depositorTok: eveTok, amount: 1_500n * U, market: v.M.market })], [eve, h.kp]);
      const h2 = await newAcct(LP_ID, 128);
      const r2 = await code([h2.ix, ltv.depositSenior(LP_ID, { ...coreOf(v), cfg: v.cfg, holder: h2.kp.publicKey, holderSigns: true, depositor: eve.publicKey, depositorTok: eveTok, amount: 1n, market: v.M.market })], [eve, h2.kp]);
      check("OUT1.outsider-senior-refused", r1 !== "LANDED" && r2 !== "LANDED" && (await lpOf(v)).capital === 2000n * U, `eve DepositSenior 1500: ${r1}; 1 atom: ${r2} (want 1046 / 1125); LP capital ${(await lpOf(v)).capital}`);
    } catch (e: any) { check("OUT.SETUP-CRASH", false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 300)}`); }
    await conservation("OUT5.conservation");
  }
  for (const sc of SCENS) if (!only.length || only.includes(sc.id)) await scen(sc);

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => x.ok === false).length, ok = rows.filter((x) => x.ok === true).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ ltv: LP_ID.toBase58(), risk: RP.toBase58(), rows, passed: ok, failed }, null, 1));
  console.log(`\nLTV-ON-RC-V8 E2E: ${ok} ok / ${failed} failed / ${rows.filter((x) => x.ok === null).length} info`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV-ON-RC-V8 E2E: ${rows.filter((x) => x.ok === true).length} ok / ${rows.filter((x) => x.ok === false).length + 1} failed (fatal)`); process.exit(1); });
