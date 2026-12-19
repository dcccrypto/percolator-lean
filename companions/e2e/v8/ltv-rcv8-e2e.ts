/**
 * LongTailVault on RiskController v8c (54f02ed6): the self-attack round-3 class A2 scenario (decision PROD-019) on the real RC v8 with the
 * stressed-mark LP lock `lpCovers` (σ 20%). v7 (PROD-027, council lean-ltv-r6 veto A2): the LTV refuses every creator withdrawal while the RC cfg has open
 * holder records (1128), so rows <scen>1 / <scen>2 and RT / RD / RW assert the refusal; before v7 (ad3be625) the same rows are RED (the creator moved the RC lock forward and
 * took 1,369.33 of 2,006 in RW). Defensive, local surfpool only.
 *   Per scenario (fresh market + RC cfg + LP + receivers + creator-only vault): hedged RC pair alice long / bob short X = 20 u, LP flat, creator junior 2,000 USDC.
 *   <scen>1: the creator's WithdrawJunior (1 atom, simulated first) is refused with 1128 and takes 0; <scen>2: the vault is untouched. (Before v7 the probe lands and the
 *   attacker's step follows: the amount is bisected by SIMULATION to the largest one the RC admits and sent.) Then the mark moves through FeedRelay cranks (no direct Core
 *   oracle push) and both holders' FULL covered closes (the client exit, client/risk-exit.ts buildExit) are tried: <scen>3, which also asserts both holders flat;
 *   <scen>3p: per-party conservation (alice, bob, LP, receivers + the dex's non-capital buckets); control <scen>C: same pair and move, no withdrawal attempt.
 *   Split-close escape <scen>3f and creator full exit <scen>4 follow. Moves up to +20% (the lock's σ) are expected to land (check rows);
 *   beyond it the outcome is recorded (info rows) to find where closes start failing.
 *   Extra suites (SCEN=): RT / RD (withdraw attempts, mark +19%, again, then +19% / back), RW (the r6 attacker's ratchet-walk-down), RS (one-sided records), RL (both paths, the
 *   RC version rule, the market-status exception: uses surfnet_setAccount on the RC cfg and market status byte), DUST (one atom), OUT (outsider money).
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

  /** v7 creator lock probe (PROD-027, council lean-ltv-r6 veto A2). One-atom simulation first: refused with LERR.rcRecordsOpen (1128) = the lock. If the LTV admits
   *  it (an LTV before v7) the attacker's step follows: the largest amount the RC admits (bisection) is withdrawn. Returns what the creator actually took. */
  const LOCK = String(ltv.LERR.rcRecordsOpen);
  const creatorTry = async (v: VT) => {
    const probe = await sim(await jrWd(v, 1n), [creator]); let amount = 1n;
    if (probe === "LANDED") amount = (await bisect(v)).aMax;
    const t0 = await tokBal(creatorTok);
    const c = amount > 0n ? await code(await jrWd(v, amount), [creator]) : `NOTHING-ADMITTED(probe ${probe})`;
    return { probe, amount, code: c, took: (await tokBal(creatorTok)) - t0 };
  };
  /** capital of the five parties of a scenario (alice, bob, LP, both receivers) plus the dex's non-capital buckets: per-party conservation (r6 LOW #3) */
  const partySum = async (v: VT, a: TK, b: TK) => {
    let cap = 0n; const each: bigint[] = [];
    for (const k of [a.pfl, b.pfl, v.rc.lp, v.rc.rxL, v.rc.rxS]) { const c = parsePortfolio(await acct(k)).capital; each.push(c); cap += c; }
    const all = await conn.getProgramAccounts(P, { commitment: "confirmed", filters: [{ dataSize: PORTFOLIO_SIZE }] }); const caps = new Map<string, bigint>();
    for (const x of all) caps.set(x.pubkey.toBase58(), parsePortfolio(x.account.data as Buffer).capital);
    const d = parseDex(await acct(DEX)); return { caps, cap, other: d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer, each, dexCap: d.totalCapital, ins: d.totalInsurance, res: d.totalResidual, rew: d.totalRewards, buf: d.totalBuffer };
  };
  const scen = async (sc: typeof SCENS[number]) => {
    const vr = VARS[sc.v]; const id = sc.id; const X = 20_000_000n; const target = 100_000_000n + (100_000_000n * sc.pct) / 100n;
    const inWindow = sc.pct <= 20n; // σ of the RC lock is 20%
    const rec = (rid: string, ok: boolean, detail: string) => (inWindow || rid.endsWith("1") || rid.endsWith("2") || rid.endsWith("5")) ? check(rid, ok, detail) : info(rid, `${ok ? "(beyond the 20% window, still LANDED) " : "(beyond the 20% window, REFUSED) "}${detail}`);
    try {
      const M = await mkRelayMarket(vr); const v = await mkVault(M, vr);
      await send([jrDep(v, 2000n * U)], [creator]);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U);
      const ps0 = await partySum(v, alice, bob); const cw0 = await tokBal(creatorTok);
      const oa = await code([open(v, alice, true, X)], [alice.kp]); const ob = await code([open(v, bob, false, X)], [bob.kp]);
      const s0 = await stOf(v);
      console.log(`     [${id}] ${vr.name} ${vr.desc}: opens ${oa}/${ob}; V ${s0.V} (${usd(s0.V)}) N(V) ${s0.N} W(model) ${s0.lm.lp.W} stress req ${s0.lm.lp.reqS} eq ${s0.lm.lp.eq} LP ${s0.lpLeg}`);
      let took = 0n, wd = "none (control)";
      if (!sc.control) {
        // v7 (PROD-027): the creator cannot withdraw while the RC cfg has open holder records (1128); before v7 the RC admitted the bound (aMax) and moved its lock forward
        const t = await creatorTry(v); took = t.took; wd = t.code; const s1 = await stOf(v);
        check(`${id}1.creator-withdrawal-refused-records-open`, t.probe === LOCK && t.code === LOCK && t.took === 0n, `V ${s0.V}: WithdrawJunior 1 atom: sim ${t.probe}, sent ${t.amount}: ${t.code}, took ${t.took} (want ${LOCK}, 0)`);
        check(`${id}2.vault-untouched-by-refused-withdrawal`, took === 0n && s1.V === s0.V && (await tokBal(creatorTok)) === cw0, `V before ${s0.V} after ${s1.V}; creator wallet delta ${(await tokBal(creatorTok)) - cw0}`);
      }
      const sw = await stOf(v); const mk0 = sw.mark;
      let moved = "no move"; if (sc.pct > 0n) { const n = await moveTo(M, target); moved = `mark ${mk0} -> ${parseMarket(await acct(M.market)).markPrice} (+${sc.pct}%) in ${n} relay cranks`; }
      const ca = await exitCode(v, alice); const aAfter = await takerLeg(v, alice); const sA = await stOf(v);
      const cb = await exitCode(v, bob); const bAfter = await takerLeg(v, bob); const sB = await stOf(v);
      const landed = ca === "LANDED" && cb === "LANDED";
      rec(`${id}3.holders-full-covered-closes-land`, oa === "LANDED" && ob === "LANDED" && landed && aAfter === "flat" && bAfter === "flat",
        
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
      {
        // r6 LOW #3: per-party conservation. The five parties' capital plus the dex's non-capital buckets are unchanged by the scenario (nothing else moved), the creator took nothing out
        const ps1 = await partySum(v, alice, bob); const allFlat = (await takerLeg(v, alice)) === "flat" && (await takerLeg(v, bob)) === "flat" && (await stOf(v)).lpLeg === "flat";
        const rp = (rid: string, ok: boolean, detail: string) => (inWindow || rid.endsWith("5")) ? check(rid, ok, detail) : info(rid, `${ok ? "(beyond the window, holds) " : "(beyond the window, DOES NOT HOLD) "}${detail}`);
        if (allFlat) rp(`${id}3p.party-conservation`, ps1.cap + ps1.other === ps0.cap + ps0.other && (sc.control || (await tokBal(creatorTok)) === cw0),
          `parties' capital ${ps0.each.join("/")} -> ${ps1.each.join("/")} (alice/bob/LP/rxL/rxS), sum ${ps0.cap} -> ${ps1.cap}, dex other buckets ${ps0.other} -> ${ps1.other}; creator wallet delta ${(await tokBal(creatorTok)) - cw0}`);
        else info(`${id}3p.party-conservation`, `not asserted: a party is still open (alice ${await takerLeg(v, alice)})`);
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
  /** the creator's full exit once the holders are flat: the RC cfg has no open record, so the lock is released and the whole V leaves */
  const creatorFullExit = async (v: VT, tag: string) => {
    const sf = await stOf(v); const t0 = await tokBal(creatorTok); const full = await code(await jrWd(v, sf.V), [creator]); const tk = (await tokBal(creatorTok)) - t0;
    const c = parseRiskCfg(await acct(v.rc.cfg));
    check(`${tag}.creator-full-exit-after-records-close`, sf.lpLeg === "flat" && full === "LANDED" && tk === sf.V, `rcLong ${c.rcLong} rcShort ${c.rcShort}; LP ${sf.lpLeg}; WithdrawJunior all ${sf.V}: ${full}, took ${tk}`);
  };
  // RT / RD (v7): the creator tries to re-anchor the RC's lock: a withdrawal at P, mark +19%, again at 1.19P, then RT: +19% again / RD: back to P. v7: every attempt is refused (1128), holders' full
  // closes land in both, and after they close the creator withdraws in full.
  for (const [id, down] of [["RT", false], ["RD", true]] as const) if (want(id)) {
    try {
      const vr = VARS.S; const M = await mkRelayMarket(vr); const v = await mkVault(M, vr); await send([jrDep(v, 2000n * U)], [creator]);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U); const X = 20_000_000n;
      await code([open(v, alice, true, X)], [alice.kp]); await code([open(v, bob, false, X)], [bob.kp]);
      const t1 = await creatorTry(v); check(`${id}1.first-withdrawal-refused`, t1.probe === LOCK && t1.code === LOCK && t1.took === 0n, `WithdrawJunior: sim ${t1.probe}, sent ${t1.amount}: ${t1.code}, took ${t1.took} (want ${LOCK}, 0)`);
      await moveTo(M, 119_000_000n);
      const t2 = await creatorTry(v); check(`${id}2.second-withdrawal-refused`, t2.probe === LOCK && t2.code === LOCK && t2.took === 0n, `at mark 119: sim ${t2.probe}, sent ${t2.amount}: ${t2.code}, took ${t2.took}`);
      const m2 = down ? 100_000_000n : 141_610_000n; const n = await moveTo(M, m2); const s = await stOf(v);
      const ca = await exitCode(v, alice), cb = await exitCode(v, bob); const aA = await takerLeg(v, alice), bA = await takerLeg(v, bob);
      check(`${id}3.holders-full-closes-after-reanchor`, ca === "LANDED" && cb === "LANDED" && aA === "flat" && bA === "flat", `creator took ${t1.took} + ${t2.took}; mark 119 -> ${m2 / U} in ${n} cranks (${down ? "back to the first mark" : "+19% again, cumulative +41.6%"}); V ${s.V}; alice ${ca} (${aA}), bob ${cb} (${bA})`);
      await creatorFullExit(v, id + "4");
    } catch (e: any) { check(`${id}.SETUP-CRASH`, false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 300)}`); }
    await conservation(`${id}5.conservation`);
  }
  // RW (council lean-ltv-r6 veto A2, the attacker's ratchet-walk-DOWN): withdraw at 100, then the mark falls in -16% steps with a creator withdrawal at each step, then the mark returns to 119 (+19% vs the first
  // anchor). Before v7: the creator takes 1,369.33 of 2,006 and both full closes at 119 are refused (107). v7: every attempt is refused (1128), both closes land, the creator then exits in full.
  if (want("RW")) {
    try {
      const vr = VARS.S; const M = await mkRelayMarket(vr); const v = await mkVault(M, vr); await send([jrDep(v, 2000n * U)], [creator]);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U); const X = 20_000_000n;
      const ps0 = await partySum(v, alice, bob); const cw0 = await tokBal(creatorTok); // before the opens: flat parties, capital only
      await code([open(v, alice, true, X)], [alice.kp]); await code([open(v, bob, false, X)], [bob.kp]);
      const w1 = await creatorTry(v);
      check("RW1.first-withdrawal-refused", w1.probe === LOCK && w1.code === LOCK && w1.took === 0n, `mark 100: sim ${w1.probe}, sent ${w1.amount}: ${w1.code}, took ${w1.took} (want ${LOCK}, 0)`);
      const steps = [84_000_000n, 70_560_000n, 59_270_000n, 49_790_000n, 41_820_000n]; const took: bigint[] = [];
      for (let k = 0; k < steps.length; k++) {
        await moveTo(M, steps[k]); const w = await creatorTry(v); took.push(w.took); const s = await stOf(v);
        const idk = k === 0 ? "RW2.0.second-withdrawal-after-down-move-admits-0" : `RW2.${k}.withdrawal-after-down-move-refused`;
        check(idk, w.probe === LOCK && w.code === LOCK && w.took === 0n, `mark ${s.mark}: sim ${w.probe}, sent ${w.amount}: ${w.code}, took ${w.took}; V ${s.V} req ${s.lm.lp.reqS} eq ${s.lm.lp.eq}`);
      }
      const total = took.reduce((x, y) => x + y, w1.took);
      check("RW2t.creator-total-taken-is-zero", total === 0n && (await tokBal(creatorTok)) === cw0, `creator took ${w1.took} + ${took.join(" + ")} = ${total} (${usd(total)} of 2,006; the pre-v7 LTV let it take 1,369.33)`);
      const n = await moveTo(M, 119_000_000n); const s2 = await stOf(v);
      const ca = await exitCode(v, alice); const aA = await takerLeg(v, alice); const cb = await exitCode(v, bob); const bA = await takerLeg(v, bob);
      check("RW3.holders-full-closes-at-119-inside-first-anchor-window", ca === "LANDED" && cb === "LANDED" && aA === "flat" && bA === "flat",
        `mark -> ${s2.mark} in ${n} cranks (+19% vs the first anchor 100); V ${s2.V}; alice ${ca} (${aA}), bob ${cb} (${bA})`);
      if (ca !== "LANDED" || cb !== "LANDED") {
        const helper = (t: TK) => exitWithSplitFallback({
          build: async (qty) => exitIxs(v, t, qty), legQty: async () => { const l = await legIn(t.pfl, v.M.market); return l ? l.rawBasis : 0n; },
          send: async (ixs) => { const c = await code(ixs, [t.kp]); return { landed: c === "LANDED", code: c === "LANDED" ? null : Number(c) || null }; } });
        const fmt = (o: Awaited<ReturnType<typeof helper>>) => `[${o.steps.map((x) => `${x.qty === "full" ? "full" : x.qty}:${x.landed ? "ok" : x.code}`).join(" ")}] -> ${o.stop} flat=${o.flat} (left ${o.remaining})`;
        const parts: string[] = [];
        if ((await takerLeg(v, alice)) !== "flat") parts.push(`alice ${fmt(await helper(alice))}`);
        if ((await takerLeg(v, bob)) !== "flat") parts.push(`bob ${fmt(await helper(bob))}`);
        if ((await takerLeg(v, alice)) !== "flat") parts.push(`alice again ${fmt(await helper(alice))}`);
        info("RW3f.split-close-fallback", `${parts.join("; ")}; alice ${await takerLeg(v, alice)}, bob ${await takerLeg(v, bob)}`);
      }
      const ps1 = await partySum(v, alice, bob);
      { const mine = new Set([alice.pfl, bob.pfl, v.rc.lp, v.rc.rxL, v.rc.rxS].map((k) => k.toBase58())); const moved: string[] = [];
        for (const [k, c1] of ps1.caps) if (!mine.has(k) && ps0.caps.get(k) !== undefined && ps0.caps.get(k) !== c1) moved.push(`${k.slice(0, 6)} ${ps0.caps.get(k)} -> ${c1}`);
        info("RW3q.other-portfolios-moved", moved.join("; ") || "none"); }
      check("RW3p.party-conservation", ps1.cap + ps1.other === ps0.cap + ps0.other, `parties' capital ${ps0.each.join("/")} -> ${ps1.each.join("/")} (alice/bob/LP/rxL/rxS), sum ${ps0.cap} -> ${ps1.cap}, dex other buckets ${ps0.other} -> ${ps1.other}; dex C ${ps0.dexCap} -> ${ps1.dexCap}, I ${ps0.ins} -> ${ps1.ins}, R ${ps0.res} -> ${ps1.res}, F ${ps0.rew} -> ${ps1.rew}, B ${ps0.buf} -> ${ps1.buf}`);
      await creatorFullExit(v, "RW4");
    } catch (e: any) { check("RW.SETUP-CRASH", false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 300)}`); }
    await conservation("RW5.conservation");
  }
  // RL (v7, PROD-027): the lock's two paths, the RC version rule, and the market-status exception. Cheats used (local simnet only): surfnet_setAccount rewrites the RC cfg version byte / length and
  // the market status byte in place (there is no RC v3 ELF in this harness; an RC cfg with another version byte is exactly what the LTV reads).
  if (want("RL")) {
    const setAcct = async (k: PublicKey, data: Buffer) => { const info = await conn.getAccountInfo(k, "confirmed"); if (!info) throw new Error("no account");
      const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
        params: [k.toBase58(), { lamports: info.lamports, data: data.toString("hex"), owner: info.owner.toBase58(), executable: false }] }) });
      const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`); };
    try {
      const vr = VARS.S; const M = await mkRelayMarket(vr);
      // RL1 / RL2: InitVault refuses an RC cfg that is not v8 (version byte != 6) or is short. A fresh market + RC + vault cfg per attempt (an LTV before v7 lands the InitVault, which consumes the cfg account).
      const tryInit = async (edit: ((good: Buffer) => Buffer) | null) => {
        const M0 = await mkRelayMarket(vr); const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M0.market, pda, vr);
        const good = Buffer.from((await conn.getAccountInfo(rcx.cfg, "confirmed"))!.data); if (edit) await setAcct(rcx.cfg, edit(good));
        return { good, r: await code([c.ix, ltv.initVault(LP_ID, { cfg: c.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market: M0.market, lpPortfolio: rcx.lp, riskProgram: RP, riskCfg: rcx.cfg, ltvPda: pda, bump,
          allowOutside: false, cooldown: 150n, floorBps: 2000n, minJunior: 500n * U, juniorOwner: creator.publicKey, root: ROOT, relayCfg: M0.relayCfg })], [c.kp]) };
      };
      {
        const g = await tryInit(null);
        check("RL0.rc-cfg-is-v8", g.good[7] === 6 && g.good.length >= 456 && g.r === "LANDED", `real RC cfg: version byte ${g.good[7]}, ${g.good.length} B, rcLong ${g.good.readBigUInt64LE(440)}, rcShort ${g.good.readBigUInt64LE(448)}; InitVault ${g.r}`);
        for (const ver of [2, 3, 5, 7]) {
          const t = await tryInit((b) => { b[7] = ver; return b; }); check(`RL1.initvault-refuses-rc-version-${ver}`, t.r === String(ltv.LERR.rcVersion), `RC cfg version byte ${ver}: InitVault ${t.r} (want ${ltv.LERR.rcVersion})`);
        }
        const t2 = await tryInit((b) => b.subarray(0, 300)); check("RL2.initvault-refuses-short-rc-cfg", t2.r !== "LANDED" && t2.r !== String(ltv.LERR.rcVersion) && /invalid account data/.test(t2.r), `RC cfg 300 B (version byte 6): InitVault ${t2.r.slice(0, 130)} (want invalid account data)`);
        const t3 = await tryInit((b) => b.subarray(0, 450)); check("RL2b.initvault-refuses-rc-cfg-without-rcshort", t3.r !== "LANDED" && /invalid account data/.test(t3.r), `RC cfg 450 B (rcShort @448 would read past the end): InitVault ${t3.r.slice(0, 130)}`);
      }
      // RL4..: a vault with open records: both withdrawal paths, version rule at withdrawal, status exception
      const v = await mkVault(M, vr); await send([jrDep(v, 2000n * U)], [creator]);
      const sh = await newAcct(LP_ID, 128);
      await send([sh.ix, ltv.depositSenior(LP_ID, { ...coreOf(v), cfg: v.cfg, holder: sh.kp.publicKey, holderSigns: true, depositor: creator.publicKey, depositorTok: creatorTok, amount: 1_000n * U, market: v.M.market })], [creator, sh.kp]);
      const alice = await mkTaker(30_000n * U), bob = await mkTaker(30_000n * U); const X = 20_000_000n;
      await code([open(v, alice, true, X)], [alice.kp]); await code([open(v, bob, false, X)], [bob.kp]);
      const rcc = parseRiskCfg(await acct(v.rc.cfg));
      check("RL4.records-open", rcc.rcLong > 0n && rcc.rcShort > 0n, `rcLong ${rcc.rcLong} rcShort ${rcc.rcShort}`);
      const extras = [{ pubkey: v.rc.rxL, isSigner: false, isWritable: true }, { pubkey: v.rc.rxS, isSigner: false, isWritable: true }];
      const exec = async () => [ltv.execRedeem(LP_ID, { ...outOf(v, creatorTok), holder: sh.kp.publicKey, owner: creator.publicKey, rcExtras: extras })];
      const e0 = await code(await exec(), [creator]);
      check("RL5.exec-redeem-refused-while-records-open", e0 === LOCK, `ExecRedeem (no request yet) with records open: ${e0} (want ${LOCK}: the lock runs before the request / cooldown checks)`);
      const j1 = await code(await jrWd(v, 1_000n * U), [creator]);
      check("RL6.withdraw-junior-refused-while-records-open", j1 === LOCK, `WithdrawJunior 1,000: ${j1} (want ${LOCK})`);
      // the real redemption path: request, cooldown, then ExecRedeem is still locked
      const sc0 = parseLtvCfg(await acct(v.cfg)); void sc0;
      await send([ltv.requestRedeem(LP_ID, { cfg: v.cfg, holder: sh.kp.publicKey, owner: creator.publicKey, lpPortfolio: v.rc.lp, shares: 1_000n * U - 1_000n })], [creator]); // every free share (the 1,000 dead shares stay): no live senior claim is left
      await waitUntil((await slotNow()) + 160n);
      const e1 = await code(await exec(), [creator]);
      check("RL7.exec-redeem-refused-after-cooldown-records-open", e1 === LOCK, `ExecRedeem after request + cooldown: ${e1} (want ${LOCK})`);
      // version byte at withdrawal time
      const rcData = (await conn.getAccountInfo(v.rc.cfg, "confirmed"))!.data; const badv = Buffer.from(rcData); badv[7] = 2; await setAcct(v.rc.cfg, badv);
      const jv = await code(await jrWd(v, 1n), [creator]); const ev = await code(await exec(), [creator]);
      check("RL8.withdrawals-refuse-rc-version", jv === String(ltv.LERR.rcVersion) && ev === String(ltv.LERR.rcVersion), `RC cfg version byte 2 after InitVault: WithdrawJunior ${jv}, ExecRedeem ${ev} (want ${ltv.LERR.rcVersion})`);
      await setAcct(v.rc.cfg, rcData);
      // market status: WINDDOWN is not final; RESOLVED and TOMBSTONED release the LTV lock (the RC / Core still apply their own rules)
      const mk = (await conn.getAccountInfo(v.M.market, "confirmed"))!.data; const withStatus = async (st: number) => { const d = Buffer.from(mk); d[4] = st; await setAcct(v.M.market, d); };
      const stRes: string[] = [];
      for (const [st, nm] of [[1, "WINDDOWN"], [2, "RESOLVED"], [3, "TOMBSTONED"]] as const) {
        await withStatus(st); const jj = await code(await jrWd(v, 1n), [creator]); const ee = await code(await exec(), [creator]); stRes.push(`${nm}: WithdrawJunior ${jj}, ExecRedeem ${ee}`);
        if (st === 1) check("RL9.winddown-is-not-final", jj === LOCK && ee === LOCK, `status WINDDOWN: WithdrawJunior ${jj}, ExecRedeem ${ee} (want ${LOCK})`);
        else check(`RL10.${nm.toLowerCase()}-releases-the-ltv-lock`, jj !== LOCK && ee !== LOCK && jj !== String(ltv.LERR.rcVersion), `status ${nm} with records open: WithdrawJunior ${jj}, ExecRedeem ${ee} (want: not ${LOCK}; whatever the RC / Core then decide is theirs)`);
      }
      info("RL10s.final-status-outcomes", stRes.join("; "));
      await withStatus(0);
      // the holders close, the records go to zero, the lock is released
      const ca = await exitCode(v, alice), cb = await exitCode(v, bob); const rc1 = parseRiskCfg(await acct(v.rc.cfg));
      check("RL11.holders-close", ca === "LANDED" && cb === "LANDED" && rc1.rcLong === 0n && rc1.rcShort === 0n, `alice ${ca}, bob ${cb}; rcLong ${rc1.rcLong} rcShort ${rc1.rcShort}`);
      // the RESOLVED ExecRedeem above already paid the first request: a second senior deposit + request + cooldown, then ExecRedeem with no record open
      const sh2 = await newAcct(LP_ID, 128);
      await send([sh2.ix, ltv.depositSenior(LP_ID, { ...coreOf(v), cfg: v.cfg, holder: sh2.kp.publicKey, holderSigns: true, depositor: creator.publicKey, depositorTok: creatorTok, amount: 1_000n * U, market: v.M.market })], [creator, sh2.kp]);
      const free2 = ltv.parseShare(await acct(sh2.kp.publicKey)).shares;
      await send([ltv.requestRedeem(LP_ID, { cfg: v.cfg, holder: sh2.kp.publicKey, owner: creator.publicKey, lpPortfolio: v.rc.lp, shares: free2 })], [creator]);
      await waitUntil((await slotNow()) + 160n);
      const t12 = await tokBal(creatorTok); const e2 = await code([ltv.execRedeem(LP_ID, { ...outOf(v, creatorTok), holder: sh2.kp.publicKey, owner: creator.publicKey, rcExtras: extras })], [creator]); const k12 = (await tokBal(creatorTok)) - t12;
      check("RL12.exec-redeem-lands-after-records-close", e2 === "LANDED" && k12 > 0n, `ExecRedeem of ${free2} shares after the holders closed: ${e2}, took ${k12}`);
      const t13 = await tokBal(creatorTok); const j13 = await code(await jrWd(v, 1_000n * U), [creator]); const k13 = (await tokBal(creatorTok)) - t13;
      check("RL13.withdraw-junior-lands-after-records-close", j13 === "LANDED" && k13 === 1_000n * U, `WithdrawJunior 1,000 after the holders closed: ${j13}, took ${k13}`);
    } catch (e: any) { check("RL.SETUP-CRASH", false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 300)}`); }
    await conservation("RL5c.conservation");
  }
  // RS (v7): one-sided records. A single open long record, and a single open short record, each lock the creator (rcLong and rcShort are both read); the lock clears when the holder closes.
  for (const [id, buys] of [["RSL", true], ["RSS", false]] as const) if (want("RS") || want(id)) {
    try {
      const vr = VARS.S; const M = await mkRelayMarket(vr); const v = await mkVault(M, vr); await send([jrDep(v, 2000n * U)], [creator]);
      const h = await mkTaker(1_000n * U); const oh = await code([open(v, h, buys, 10_000_000n)], [h.kp]); const c0 = parseRiskCfg(await acct(v.rc.cfg));
      const t = await creatorTry(v);
      check(`${id}1.one-sided-${buys ? "long" : "short"}-record-locks-the-creator`, oh === "LANDED" && (buys ? c0.rcLong > 0n && c0.rcShort === 0n : c0.rcShort > 0n && c0.rcLong === 0n) && t.probe === LOCK && t.code === LOCK && t.took === 0n,
        `open ${oh}: rcLong ${c0.rcLong} rcShort ${c0.rcShort}; WithdrawJunior: sim ${t.probe}, sent ${t.amount}: ${t.code}, took ${t.took} (want ${LOCK}, 0)`);
      const ch = await exitCode(v, h); const c1 = parseRiskCfg(await acct(v.rc.cfg)); await creatorFullExit(v, `${id}2`);
      check(`${id}3.holder-closes-records-zero`, ch === "LANDED" && c1.rcLong === 0n && c1.rcShort === 0n, `holder close ${ch}; rcLong ${c1.rcLong} rcShort ${c1.rcShort}`);
    } catch (e: any) { check(`${id}.SETUP-CRASH`, false, `scenario aborted: ${String(e?.message ?? e).replace(/\s+/g, " ").slice(0, 300)}`); }
    await conservation(`${id}5.conservation`);
  }
  // DUST (A6): one RC atom held against the LP; what can the creator still take, and does the exit clear when the holder closes?
  if (want("DUST")) {
    try {
      const vr = VARS.S; const M = await mkRelayMarket(vr); const v = await mkVault(M, vr); await send([jrDep(v, 2000n * U)], [creator]);
      const dust = await mkTaker(1_000n * U); const od = await code([open(v, dust, true, 1n)], [dust.kp]);
      const s0 = await stOf(v); const t0 = await tokBal(creatorTok); const all = await code(await jrWd(v, s0.V), [creator]); const tk = (await tokBal(creatorTok)) - t0;
      const lk = await code(await jrWd(v, 1n), [creator]);
      info("DUST1.one-atom-holds-creator", `1-atom RC long ${od}; V ${s0.V}; full-V WithdrawJunior: ${all} (took ${tk}); 1 atom: ${lk}; so the whole ${usd(s0.V)} stays locked while the atom is open (v7: a single open record locks the creator, it is the disclosed creator-side lock)`);
      check("DUST2.creator-locked-while-the-atom-is-open", all === LOCK && lk === LOCK && tk === 0n, `full-V WithdrawJunior ${all}, 1 atom ${lk}, took ${tk} (want ${LOCK}, 0): the dust holder keeps the creator locked until it closes (R30d)`);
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
