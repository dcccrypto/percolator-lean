/**
 * BufferTranche FINDINGS-12 e2e (add-on checklist item 4, lane addon-mutants): a CAPPED senior exit, live > cap, on a real cluster path.
 * CompleteExit pays `min(live, cap)` (BufferTranche.lean handleCompleteExit `let outVal := if live <= cap then live else cap`), with
 * cap = shares * claim / ss fixed at RequestExit and live = x * sv / ss at completion. No earlier suite reaches live > cap (main X6 donates
 * while a senior deficit is open, so the donation only restores sv toward claim and live stays below cap); the hand mutant BtNoCap
 * (`live <= cap + live`, pays live) survived all of them.
 * Why live > cap needs a gain ABOVE the senior deficit: the settle keeps sv <= claim (theorem settle_sv_le_claim), so live > cap needs the
 * claim per share to rise between request and completion. Only the gain split does that (sv and claim both + sg, sg = rem * seniorGainBps / 1e4,
 * after the senior and junior deficits are restored); a restoration raises sv but not claim, and a senior deposit keeps claim/ss (up to rounding).
 * State sequence (no forged state, no cheatcode but the clock): sv == claim, alice requests (cap = x * claim / ss), anyone donates to the
 * market buffer (Core DepositBuffer, permissionless), alice completes after the delay: the program's own sync splits the gain, live > cap, pays cap.
 *   Z0  world: one launched market, one tranche (gain 80%), junior 40, alice 100, bob 50; sv == claim
 *   Z1  capped exit: live > cap -> pays cap exactly (token delta AND ledger sv/claim/shares afterwards)   [kills BtNoCap]
 *   Z2  boundary live == cap -> pays live == cap. The `<=` -> `<` flip of the same line is NOT observable here: at live == cap both arms
 *       give the same value (equal-value, not a kill).
 * The donation is sized so that Market.buffer == 2 * IM totalShares: the InsuranceModule leg then pays an even amount exactly
 * (ims = out / 2, paid = 2 * ims), so the token delta can be compared with cap with no IM rounding dust.
 * Env: as btranche-findings10-e2e.ts (BT_ABI=7, run by e2e-btranche.sh with TEST=btranche-findings12-e2e.ts).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, deriveOracleAuth, adapterInit, depositBuffer } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool, parseInsPool, parseModuleInsReceipt, MODULE_INS_RECEIPT_SIZE } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, ADAPTER_CFG_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { MARKET_RECORD_SIZE, deriveSplitPda, launchMarket, LaunchParams } from "../client/launcher.js";
import { pushFeedOf, initLauncherV7, activateV7, V7_MAX_STALENESS, V7_MAX_FEED_AGE, V7_MAX_CONF_BPS } from "./btranche-world.js";
import {
  BT_DEAD_SHARES, deriveTranchePda, initTranche, trancheVerifyAccounts, depositSenior, depositJunior, requestExit, completeExit, initPins,
  parseTrCfg, parseTrReceipt, settle, seniorRedeem, claimOut, seniorExit, liveNavOf, hasRealSenior, type TrEnv, type Led,
} from "../client/btranche.js";

const ABI = Number(process.env.BT_ABI ?? "7");
const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!), BT = new PublicKey(process.env.BTRANCHE_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const TOLY_BTC_ADP = new PublicKey(mani.markets.BTC.adapterCfg);
const TOKEN_PROGRAM = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
const [VAULT] = deriveDexVault(P, DEX);
const VA = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");

type Row = { id: string; ok: boolean; detail: string }; const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => Buffer.from((await conn.getAccountInfo(k, "confirmed"))!.data);
const sendRaw = (ixs: TransactionInstruction[], s: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
const rentFor = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
const tokFor = (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
const slotNow = async () => BigInt(await conn.getSlot("confirmed"));
async function waitSlot(target: bigint) { while ((await slotNow()) < target) await sleep(200); }
const U = (a: bigint) => `${a / 1_000_000n}.${(a % 1_000_000n).toString().padStart(6, "0")}`;
const showL = (l: Led) => `sv ${U(l.sv)} claim ${U(l.claim)} jv ${U(l.jv)} jclaim ${U(l.jclaim)}`;
const ledEq = (a: Led, b: Led) => a.sv === b.sv && a.claim === b.claim && a.jv === b.jv && a.jclaim === b.jclaim;

// ------------------------------------------------------------------ market builder (as findings10: launcher v7, push-oracle Pyth leg)
const [PFEED, PBUMP] = pushFeedOf(FEED_ID);
async function writeFeed(priceE6: bigint) {
  const { slot, unixTs } = await clusterClock(conn);
  await localSetFeed(conn, PFEED, mockPythBytes({ authority: PFEED, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}
const PRICE0 = 100_000_000n;
const LPARAMS: LaunchParams = { initPrice: PRICE0, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: V7_MAX_STALENESS, minMm: 1000n };
let FEED_TYPE = 0;
async function launch(creator: Keypair) {
  await writeFeed(PRICE0);   // the push feed must exist before the launcher cfg names it
  const lcfg = await initLauncherV7({ send: sendRaw, newProgAcct, lp: LP, P, DEX, IM, OA, PVP, funder: funder.publicKey, protocolOwner: Keypair.generate(), feedOwner: MOCK_PYTH, pfeed: PFEED, pbump: PBUMP,
    protocolBps: 2000n, bufferBps: 1200n, lpBps: 0n, minTradeFeeBps: 5n, bufCooldown: 0n, bufDelay: 0n });
  await writeFeed(PRICE0);
  const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
  const [split, bump] = deriveSplitPda(LP, rec.kp.publicKey);
  const [pool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, 0n, 0n, 1);
  const ip = insInitPool(IM, { payer: funder.publicKey, market: mkt.kp.publicKey, dex: DEX, quoteMint: MINT, percolatorProgram: P, cooldownSlots: 0n, withdrawDelaySlots: 0n, poolKind: 1 });
  const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
  await sendRaw([rec.ix, mkt.ix, launchMarket(LP, { cfg: lcfg.cfg, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
    oracleAuth, splitPda: split, bump, bufBump, params: { ...LPARAMS, bufferAuth: pool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
  await sendRaw([ip], []);
  await sendRaw([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: adp.publicKey, lamports: await rentFor(ADAPTER_CFG_SIZE), space: ADAPTER_CFG_SIZE, programId: OA }),
    adapterInit(OA, { cfg: adp.publicKey, payer: funder.publicKey, percolator: P, market: mkt.kp.publicKey, feed: PFEED, feedType: FEED_TYPE, maxFeedAge: V7_MAX_FEED_AGE, maxConfBps: V7_MAX_CONF_BPS, fundingBpsPerStep: 0n, feedId: FEED_ID }),
    activateV7(LP, { cfg: lcfg.cfg, registry: lcfg.registry, record: rec.kp.publicKey, market: mkt.kp.publicKey, adapterCfg: adp.publicKey, bufPool: pool, pfeed: PFEED })], [adp]);
  return { rec: rec.kp.publicKey, mkt: mkt.kp.publicKey, pool };
}

const CFG_SIZE = 480, REC_SIZE = 104, IMREC_SIZE = MODULE_INS_RECEIPT_SIZE;
const G_BPS = 8000n;
const PARAMS = { seniorGainBps: G_BPS, juniorMinBps: 2000n, exitDelay: 40n, exitMode: 0n, minDeposit: 1_000_000n, exitWindow: 10n };

async function main() {
  console.log(`btranche FINDINGS-12 e2e (ABI ${ABI}): RPC ${RPC} tranche ${BT.toBase58()}`);
  FEED_TYPE = (await acct(TOLY_BTC_ADP))[5];
  const creator = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate(), donor = Keypair.generate();
  await sendRaw([creator, alice, bob, donor].map((k) => SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 50_000_000 })), []);
  await sendRaw([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: IM, launcherProg: LP })], []);

  // ================= Z0 world
  const L = await launch(creator);
  const trCfg = await newProgAcct(BT, CFG_SIZE); const [PDA] = deriveTranchePda(BT, trCfg.kp.publicKey);
  const staging = await tokFor(PDA);
  const tok: Record<string, PublicKey> = {};
  for (const [n, k] of Object.entries({ creator, alice, bob, donor })) { tok[n] = await tokFor(k.publicKey); await mintTo(conn, funder, MINT, tok[n], funder, 1_000_000_000n, [], { commitment: "confirmed" }); }
  const imRec = await newProgAcct(IM, IMREC_SIZE);
  const verify = await trancheVerifyAccounts(conn, L.rec);
  await sendRaw([trCfg.ix, imRec.ix, initTranche({ prog: BT, percProg: P, imProg: IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: L.rec, juniorOwner: creator.publicKey,
    tokenProgram: TOKEN_PROGRAM, params: PARAMS, verify, cfg: trCfg.kp.publicKey, staging, imReceipt: imRec.kp.publicKey })], [trCfg.kp, imRec.kp, creator]);
  const env: TrEnv = { prog: BT, cfg: trCfg.kp.publicKey, staging, imReceipt: imRec.kp.publicKey, pool: L.pool, dex: DEX, market: L.mkt, mint: MINT, dexVault: VAULT, tokenProgram: TOKEN_PROGRAM, imProg: IM, percProg: P };
  await sendRaw([depositJunior(env, { owner: creator.publicKey, sourceToken: tok.creator, amount: 40_000_000n, imReceiptSigner: true })], [creator, imRec.kp]);
  const recA = await newProgAcct(BT, REC_SIZE), recB = await newProgAcct(BT, REC_SIZE);
  await sendRaw([recA.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recA.kp.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: tok.alice, amount: 100_000_000n })], [recA.kp, alice]);
  await sendRaw([recB.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recB.kp.publicKey, freshReceipt: true, owner: bob.publicKey, sourceToken: tok.bob, amount: 50_000_000n })], [recB.kp, bob]);
  const RA = recA.kp.publicKey, RB = recB.kp.publicKey;

  const snap = async () => {
    const cfg = parseTrCfg(await acct(env.cfg)); const pool = parseInsPool(await acct(L.pool)); const mkt = parseMarket(await acct(L.mkt));
    const rec = parseModuleInsReceipt(await acct(env.imReceipt));
    const V = liveNavOf(rec.shares, mkt.buffer, pool.totalShares);
    return { cfg, pool, mkt, rec, V, led: { sv: cfg.sv, claim: cfg.claim, jv: cfg.jv, jclaim: cfg.jclaim } as Led };
  };
  /** the IM leg of exitIm (as main X6): shares = out * TS / B (floor), tokens = shares * B / TS (floor) */
  const imPayOf = (out: bigint, s: { pool: { totalShares: bigint }; mkt: { buffer: bigint } }) => ((out * s.pool.totalShares) / s.mkt.buffer) * s.mkt.buffer / s.pool.totalShares;

  /** one exit: request `x` shares of `rec_`, run `between` (after the request, before the unlock), complete; checks the payout and the books */
  async function exitRow(tag: string, who: Keypair, rec_: PublicKey, destTok: PublicKey, x: bigint, between: () => Promise<void>, expectRel: "above" | "equal") {
    const s0 = await snap();
    await sendRaw([requestExit(env, { receipt: rec_, owner: who.publicKey, shares: x })], [who]);
    const t = parseTrReceipt(await acct(rec_)), c1 = (await snap()).cfg;
    const capExp = claimOut(x, c1.seniorShares, c1.claim);
    check(`${tag}.ticket-cap`, t.pending === x && t.capVal === capExp && c1.sv === c1.claim,
      `request ${x} shares at sv == claim (${U(c1.sv)} / ${U(c1.claim)}, ss ${c1.seniorShares}): cap = x * claim / ss = ${U(t.capVal)} (model ${U(capExp)}), unlock ${t.unlock}`);
    void s0;
    await between();
    await waitSlot(t.unlock);
    const pre = await snap(), preTok = await tokBal(destTok), recPre = parseTrReceipt(await acct(rec_));
    const settled = settle(hasRealSenior(pre.cfg.seniorShares), G_BPS, pre.led, pre.V);   // the program's own sync to the NAV at completion
    const live = seniorRedeem(x, pre.cfg.seniorShares, settled.sv);
    const [outVal, sv2, cl2] = seniorExit(x, pre.cfg.seniorShares, settled.sv, settled.claim, t.capVal);
    const imPay = imPayOf(outVal, pre);
    const rel = live > t.capVal ? "above" : live === t.capVal ? "equal" : "below";
    check(`${tag}.live-${expectRel}-cap`, rel === expectRel && imPay === outVal,
      `at completion the settle gives ${showL(settled)} (NAV ${U(pre.V)}): live = x * sv / ss = ${U(live)} vs cap ${U(t.capVal)} -> ${rel}; model pays ${U(outVal)}, IM leg exact (${U(imPay)})`);
    await sendRaw([await completeExit(conn, env, { receipt: rec_, owner: who.publicKey, destToken: destTok })], [who]);
    const post = await snap(), paid = (await tokBal(destTok)) - preTok, recPost = parseTrReceipt(await acct(rec_));
    const want = expectRel === "above" ? t.capVal : live;
    check(`${tag}.paid-${expectRel === "above" ? "cap" : "live"}`, paid === want && outVal === want && want === (live < t.capVal ? live : t.capVal),
      `token delta ${U(paid)} == ${expectRel === "above" ? "cap" : "live == cap"} ${U(want)} (live ${U(live)}, cap ${U(t.capVal)})`);
    const expLed: Led = { sv: sv2, claim: cl2, jv: settled.jv, jclaim: settled.jclaim };
    check(`${tag}.ledger-after`, ledEq(post.led, expLed) && post.cfg.sv === settled.sv - want && post.cfg.seniorShares === pre.cfg.seniorShares - x
      && recPost.shares === recPre.shares - x && recPost.pending === 0n && recPost.unlock === 0n && recPost.capVal === 0n && post.cfg.sv + post.cfg.jv === post.V && post.cfg.sv <= post.cfg.claim,
      `books ${showL(post.led)} == model seniorExit (${showL(expLed)}): sv = ${U(settled.sv)} - ${U(want)}, claim = max(${U(settled.claim)} - ${U(claimOut(x, pre.cfg.seniorShares, settled.claim))}, sv'), `
      + `ss ${pre.cfg.seniorShares} -> ${post.cfg.seniorShares}, receipt shares ${recPre.shares} -> ${recPost.shares}, ticket cleared; sv + jv == NAV ${U(post.V)}`);
    return { live, cap: t.capVal, settled, post };
  }

  {
    const c = (await snap()).cfg, ra = parseTrReceipt(await acct(RA)), rb = parseTrReceipt(await acct(RB));
    check("Z0.world", c.sv === c.claim && c.sv > 0n && c.jv > 0n &&c.seniorShares === ra.shares + rb.shares + BT_DEAD_SHARES,
      `junior ${U(c.jv)}, alice ${ra.shares} + bob ${rb.shares} + dead ${BT_DEAD_SHARES} shares, ${showL({ sv: c.sv, claim: c.claim, jv: c.jv, jclaim: c.jclaim })}: no deficit`);
  }

  // ================= Z1 capped exit: a gain ABOVE every deficit arrives while alice's ticket is pending
  {
    const x = 20_000_000n;
    const r = await exitRow("Z1", alice, RA, tok.alice, x, async () => {
      const s = await snap();
      // donation so that Market.buffer == 2 * IM totalShares (exact IM payout of an even amount); a gain of ~the whole NAV
      const D = 2n * s.pool.totalShares - s.mkt.buffer;
      if (D <= 0n) throw new Error(`buffer ${s.mkt.buffer} >= 2 * totalShares ${s.pool.totalShares}`);
      await sendRaw([depositBuffer(P, VA, { market: L.mkt, depositor: donor.publicKey, sourceToken: tok.donor, amount: D })], [donor]);
      const m = parseMarket(await acct(L.mkt));
      console.log(`  donor DepositBuffer ${U(D)} (permissionless Core op): Market.buffer ${U(s.mkt.buffer)} -> ${U(m.buffer)}, IM totalShares ${s.pool.totalShares}`);
    }, "above");
    const uncapped = r.settled.sv - r.live;   // what the stayers would hold if the exit paid live
    check("Z1.stayers-keep-gain", r.live > r.cap && r.post.cfg.sv - uncapped === r.live - r.cap,
      `the part of the gain on alice's shares above her cap stays with the stayers: senior value ${U(r.post.cfg.sv)} on ${r.post.cfg.seniorShares} shares = uncapped ${U(uncapped)} + ${U(r.post.cfg.sv - uncapped)} (want live - cap = ${U(r.live - r.cap)})`);
  }

  // ================= Z2 boundary: live == cap (no NAV change while pending; sv == claim again after Z1)
  {
    const c = (await snap()).cfg, s = await snap();
    // an exit size whose value is even (exact IM leg at buffer == 2 * totalShares) and below bob's shares
    let y = 10_000_000n; while (seniorRedeem(y, c.seniorShares, c.sv) % 2n !== 0n || imPayOf(seniorRedeem(y, c.seniorShares, c.sv), s) !== seniorRedeem(y, c.seniorShares, c.sv)) y += 1n;
    await exitRow("Z2", bob, RB, tok.bob, y, async () => {}, "equal");
    console.log("  Z2: at live == cap both arms of `if live <= cap then live else cap` give the same value, so the `<=` -> `<` flip is equal-value (not observable)");
  }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, tranche: BT.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nBTRANCHE FINDINGS-12 E2E (ABI ${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE FINDINGS-12 E2E (ABI 7): fatal`); process.exit(1); });
