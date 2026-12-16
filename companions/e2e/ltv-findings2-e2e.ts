/**
 * Council lean-ltv-r2 regression (lane lean-ltv-fix2): one block per r2 finding, independent rows (each builds its own market, relay
 * and vault attempt; only the root is shared), written for the FIXED behaviour so they go RED on the reviewed LTV e171a6e3 and GREEN
 * on LTV v3.
 *   S0-S5, P1b-P1c  r2 #1 HIGH: the relay's source owner / guardian / terms are pinned by the upgrade-authority root (1120/1121/1122).
 *   X0-X5           r2 #2 MED: the RC-routed hedged pair lock is a NAMED RESIDUAL (spec R26): rows state its behaviour, cost and the
 *                   escape (a junior top-up), and test the client headroom helper. These rows are GREEN on the reviewed ELF too.
 *   E1              r2 #4 LOW: ExecRedeem is not gated on oracle age (exit liveness, spec R27): a senior exit lands at par on a stale mark.
 * Run it on the reviewed ELFs with LTV_SO=<reviewed> LTV_ROOT_SIZE=144 (v2 root layout) to see the RED rows.
 * Env: as ltv-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, RISK_ID, LTV_ID, FEEDRELAY_ID, RC2_ID, HOME, OUT_JSON).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo, getAccount } from "@solana/spl-token";
import { deriveDexVault, createMarket, initPortfolio, depositCollateral, refreshLeg, trade as coreTrade, marketParamsProblem } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseDex, parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { mockPythBytes, clusterClock, MOCK_PYTH, MOCK_FEED_SIZE } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import * as rc from "../client/ltv-rc3.js";
import { RC_CFG_SIZE, deriveRcPda, Dials, RERR } from "../client/ltv-rc3.js";
import * as ltv from "../client/ltv.js";
import { LERR, LTV_CFG_SIZE, SHARE_SIZE, ROOT_SIZE, deriveLtvPda, parseLtvCfg, parseShare, juniorVal, programDataOf, assertRelayPinned, lpExitHeadroom, syncStaleRecords, assertDialAuthority } from "../client/ltv.js";
import { RELAY_CFG_SIZE, SOURCE_PYTH_V2, initRelay, crank as relayCrank, deriveRelayPda, initRoot, registerSource, derivePushFeed } from "../client/feedrelay.js";

const RPC = process.env.SOLANA_RPC_URL!;
const LANE = process.env.LTV_EXIT_LANE === "1"; // v5: the root declares the RC exit lane (RC-LTV-1 gate 1)
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const RP = new PublicKey(process.env.RISK_ID!), LP_ID = new PublicKey(process.env.LTV_ID!);
const FR = new PublicKey(process.env.FEEDRELAY_ID!), RC2 = new PublicKey(process.env.RC2_ID!);
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const U = 1_000_000n;
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
// FeedRelay v3: a Pyth source is the push-oracle PDA [shard, feed id] of MOCK_PUSH, registered in the relay root by the registrar (pattern of feedrelay-longrun-e2e.ts)
const MOCK_PUSH = Keypair.generate().publicKey, relayRegistrar = Keypair.generate();
let nextShard = 1, relayRegCount = 0;

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
const errText = (e: any) => `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
const errCode = (e: any) => { const m = /custom program error: 0x([0-9a-f]+)/i.exec(errText(e)); return m ? parseInt(m[1], 16) : null; };
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  try { await send(ixs, signers); check(id, false, `${why}: LANDED, expected error ${code}`); return false; }
  catch (e: any) { const got = errCode(e); check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + errText(e).replace(/\s+/g, " ").slice(0, 160)} (want ${code})`); return true; }
}
async function expectLand(id: string, ixs: TransactionInstruction[], signers: Keypair[], why: string) {
  try { await send(ixs, signers); check(id, true, `${why}: landed`); return true; }
  catch (e: any) { const got = errCode(e); check(id, false, `${why}: REFUSED ${got !== null ? "with " + got + " " : ""}${errText(e).replace(/\s+/g, " ").slice(0, 220)}`); return false; }
}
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
async function waitSlots(n: bigint) { const s0 = await slotNow(); while ((await slotNow()) < s0 + n) await new Promise((r) => setTimeout(r, 250)); }
async function waitUntil(slot: bigint) { while ((await slotNow()) < slot) await new Promise((r) => setTimeout(r, 300)); }
const usd = (x: bigint) => `${x / U}.${String(x % U).padStart(6, "0").slice(0, 2)}`;
/** A mock-Pyth price account at `src`; `owner` defaults to the allowlisted mock Pyth program, any other owner = a self-owned source. */
async function writeSource(src: PublicKey, priceE6: bigint, owner: PublicKey = MOCK_PYTH) {
  const { slot, unixTs } = await clusterClock(conn);
  const data = mockPythBytes({ authority: funder.publicKey, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n });
  const pad = Buffer.concat([data, Buffer.alloc(Math.max(0, 134 - data.length))]);
  const r = await fetch((conn as any).rpcEndpoint, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [src.toBase58(), { lamports: 2_000_000, data: pad.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}

async function main() {
  console.log(`ltv findings e2e: RPC ${RPC} core ${P.toBase58()} risk ${RP.toBase58()} ltv ${LP_ID.toBase58()} relay ${FR.toBase58()} rc2 ${RC2.toBase58()}`);
  {
    const prog = await acct(P); const pdd = await acct(new PublicKey(prog.subarray(4, 36)));
    const want = LEAN_CODE.percolator; const sha = crypto.createHash("sha256").update(pdd.subarray(45, 45 + want.len)).digest("hex");
    check("C0.core-hash", sha === want.sha256 && pdd.subarray(45 + want.len).every((x) => x === 0), `on-chain Core sha256 ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (d8dee78)`);
    for (const [nm, id, so] of [["risk", RP, process.env.RISK_SO!], ["ltv", LP_ID, process.env.LTV_SO!]] as const) {
      const p = await acct(id); const pd = await acct(new PublicKey(p.subarray(4, 36))); const local = fs.readFileSync(so);
      const h = crypto.createHash("sha256").update(pd.subarray(45, 45 + local.length)).digest("hex");
      console.log(`     ${nm} ELF on chain sha256 ${h} (${local.length} B)`);
    }
  }
  await conservation("C1.conservation-start");

  const [creator, bob, carol, eve, dave, oracle, riskAuth, riskKey, feeSink] = Array.from({ length: 9 }, () => Keypair.generate());
  const tokFor = async (owner: PublicKey, amt = 0n) => { await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: owner, lamports: 20_000_000 })], []); const t = await createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" }); if (amt) await mintTo(conn, funder, MINT, t, funder, amt, [], { commitment: "confirmed" }); return t; };
  const creatorTok = await tokFor(creator.publicKey, 200_000_000n * U), bobTok = await tokFor(bob.publicKey, 20_000n * U), carolTok = await tokFor(carol.publicKey, 20_000n * U);
  const eveTok = await tokFor(eve.publicKey, 20_000n * U), daveTok = await tokFor(dave.publicKey, 20_000n * U);
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: eve.publicKey, lamports: 50_000_000 })], []);

  const params = { initPrice: 100_000_000n, imBps: 3000n, mmBps: 1500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 150n, maxOi: 10_000_000_000n, maxStaleness: 9000n, minMm: 1_000_000n, rewardRecipient: feeSink.publicKey };
  const prob = marketParamsProblem(params as any); if (prob) throw new Error(`market params: ${prob}`);
  // FeedRelay v3: one relay root per run (identity root): the registrar registers each source; Pyth source owner = MOCK_PYTH
  await send([initRoot(FR, { authority: funder.publicKey, registrar: relayRegistrar.publicKey, pythPushProg: MOCK_PUSH, ownerPyth: MOCK_PYTH })], []);
  type RM = { market: PublicKey; relayCfg: PublicKey; src: PublicKey; pda: PublicKey };
  type RelayOpts = { alpha?: bigint; maxStaleness?: bigint; srcOwner?: PublicKey; guardian?: PublicKey; maxSourceAge?: bigint; maxConfBps?: bigint };
  const mkRelayMarket = async (o: RelayOpts = {}): Promise<RM> => {
    const rcfg = await newAcct(FR, RELAY_CFG_SIZE), m = await newAcct(P, MARKET_SIZE);
    const shard = nextShard++; const [srcKey, srcBump] = derivePushFeed(MOCK_PUSH, shard, FEED_ID); const src = { publicKey: srcKey };
    const [pda, bump] = deriveRelayPda(FR, rcfg.kp.publicKey); const px = params.initPrice;
    await writeSource(src.publicKey, px, o.srcOwner ?? MOCK_PYTH);
    const rootIdx = relayRegCount; await send([registerSource(FR, { registrar: relayRegistrar.publicKey, source: src.publicKey, sourceType: SOURCE_PYTH_V2, shard, bump: srcBump })], [relayRegistrar]); relayRegCount++;
    await send([rcfg.ix, m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: pda, params: { ...params, initPrice: px, maxStaleness: o.maxStaleness ?? params.maxStaleness } }),
      initRelay(FR, { cfg: rcfg.kp.publicKey, percolator: P, source: src.publicKey, guardian: o.guardian ?? oracle.publicKey, feedOrMarket: m.kp.publicKey,
        params: { sourceType: SOURCE_PYTH_V2, mode: 1, maxSourceAge: o.maxSourceAge ?? 60n, maxConfBps: o.maxConfBps ?? 50n, feedId: FEED_ID, pdaBump: bump, ewmaAlphaBps: o.alpha ?? 5000n, ewmaMaxDevBps: 500n, multBps: 0n, minFundDt: 1n, rootIdx } })], [rcfg.kp, m.kp]);
    return { market: m.kp.publicKey, relayCfg: rcfg.kp.publicKey, src: src.publicKey, pda };
  };
  const mkRawMarket = async (): Promise<RM> => {
    const m = await newAcct(P, MARKET_SIZE);
    await send([m.ix, createMarket(P, { dex: DEX, market: m.kp.publicKey, mint: MINT, oracleAuth: oracle.publicKey, params })], [m.kp]);
    return { market: m.kp.publicKey, relayCfg: PublicKey.default, src: PublicKey.default, pda: oracle.publicKey };
  };
  const crankIx = (M: RM) => relayCrank(FR, { cfg: M.relayCfg, market: M.market, source: M.src, relayPda: M.pda, percolator: P });
  const dials = (lpAuth: PublicKey, auth?: PublicKey): Dials => ({
    lambdaBps: 30_000n, kinkBps: 5_000n, utilMaxBps: 200n, spreadBps: 20n, lLaunch: 300n,
    thr: [1_000_000_000n, 10_000_000_000n, 100_000_000_000n], lev: [300n, 320n, 333n], epochSlots: 9_000n, minAgeSlots: 0n,
    reportTtl: 216_000n, nFloorAtoms: 200_000_000n, venueMode: 0, attMaxTier: 1, riskAuth: auth ?? riskAuth.publicKey, lpAuth, riskKey: riskKey.publicKey });
  const mkRc = async (market: PublicKey, lpAuth: PublicKey, rcProg: PublicKey = RP, auth?: PublicKey) => {
    const cfg = await newAcct(rcProg, RC_CFG_SIZE), lp = await newAcct(P, PORTFOLIO_SIZE); const [pda, bump] = deriveRcPda(rcProg, cfg.kp.publicKey);
    await send([cfg.ix, lp.ix, rc.initRisk(rcProg, { cfg: cfg.kp.publicKey, payer: funder.publicKey, percolator: P, dex: DEX, market, lpPortfolio: lp.kp.publicKey, rcPda: pda, bump, dials: dials(lpAuth, auth) })], [cfg.kp, lp.kp]);
    return { cfg: cfg.kp.publicKey, lp: lp.kp.publicKey, pda, prog: rcProg };
  };

  // ================= root: the upgrade authority pins the canonical program ids AND the oracle policy (v3)
  const ROOT_SZ = process.env.LTV_ROOT_SIZE ? Number(process.env.LTV_ROOT_SIZE) : ROOT_SIZE; // 144 = reviewed v2 ELF, 272 = v3
  const DEC = Keypair.generate().publicKey; // an unrelated allowlist entry: MOCK_PYTH sits at position 1
  const rootIxFor = (root: PublicKey, auth: PublicKey, o: { guardian?: PublicKey; owners?: PublicKey[] } = {}) =>
    ltv.initRoot(LP_ID, { root, authority: auth, programData: programDataOf(LP_ID), percolator: P, riskProgram: RP, feedRelay: FR, oracleGuardian: o.guardian ?? oracle.publicKey, dialAuth: riskAuth.publicKey, feedOwners: o.owners ?? [DEC, MOCK_PYTH], exitLane: LANE });
  { const r = await newAcct(LP_ID, ROOT_SZ);
    await expectFail("P1b.root-zero-guardian-refused", [r.ix, rootIxFor(r.kp.publicKey, funder.publicKey, { guardian: PublicKey.default })], [r.kp], LERR.badParams, "InitRoot with a zero oracle guardian (a relay with any guardian could never be refused)"); }
  { const r = await newAcct(LP_ID, ROOT_SZ);
    await expectFail("P1c.root-no-feed-owner-refused", [r.ix, rootIxFor(r.kp.publicKey, funder.publicKey, { owners: [PublicKey.default] })], [r.kp], LERR.badParams, "InitRoot with an empty source-owner allowlist (every relay would be refused / nothing pinned)"); }
  const rootKp = await newAcct(LP_ID, ROOT_SZ);
  const rootOk = await trySend([rootKp.ix, rootIxFor(rootKp.kp.publicKey, funder.publicKey)], [rootKp.kp]);
  if (!rootOk) await send([rootKp.ix], [rootKp.kp]);
  const ROOT = rootKp.kp.publicKey;
  let rootObj: ltv.LtvRoot | null = null;
  { let ok = false; try { rootObj = ltv.parseRoot(await acct(ROOT)); ok = rootObj.oracleGuardian.equals(oracle.publicKey) && rootObj.feedOwners.length === 2 && rootObj.feedOwners[1].equals(MOCK_PYTH) && rootObj.version === ltv.ROOT_VERSION; } catch { ok = false; }
    check("P0c.root-v3-books-oracle-policy", ok, `root (${ROOT_SZ} B) ${ok ? "holds guardian " + oracle.publicKey.toBase58().slice(0, 6) + "… and 2 source owners" : "has no oracle policy (v2 root layout)"}`); }
  // the policy the client knows (independent of the on-chain root bytes, so the client rows do not cascade from P0c)
  const policy: ltv.LtvRoot = { version: 2, percolator: P, riskProgram: RP, feedRelay: FR, authority: funder.publicKey, createdSlot: 0n, oracleGuardian: oracle.publicKey, dialAuth: riskAuth.publicKey, feedOwners: [DEC, MOCK_PYTH] };

  type Init = { allowOutside?: boolean; relayCfg?: PublicKey };
  type VT = { cfg: PublicKey; pda: PublicKey; rc: { cfg: PublicKey; lp: PublicKey; pda: PublicKey; prog: PublicKey }; M: RM };
  const initIx = (M: RM, rcx: VT["rc"], c: PublicKey, pda: PublicKey, bump: number, o: Init = {}) =>
    ltv.initVault(LP_ID, { cfg: c, payer: funder.publicKey, percolator: P, dex: DEX, market: M.market, lpPortfolio: rcx.lp, riskProgram: rcx.prog, riskCfg: rcx.cfg, ltvPda: pda, bump,
      allowOutside: o.allowOutside ?? true, cooldown: 150n, floorBps: 2000n, minJunior: 500n * U, juniorOwner: creator.publicKey, root: ROOT, relayCfg: o.relayCfg ?? M.relayCfg });
  const mkVault = async (M: RM, o: Init = {}): Promise<VT> => {
    const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey);
    const rcx = await mkRc(M.market, pda);
    await send([c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, o)], [c.kp]);
    return { cfg: c.kp.publicKey, pda, rc: rcx, M };
  };
  const badInit = async (id: string, M: RM, o: Init, code: number, why: string, dialAuth?: PublicKey) => {
    const c = await newAcct(LP_ID, LTV_CFG_SIZE); const [pda, bump] = deriveLtvPda(LP_ID, c.kp.publicKey); const rcx = await mkRc(M.market, pda, RP, dialAuth);
    await expectFail(id, [c.ix, initIx(M, rcx, c.kp.publicKey, pda, bump, o)], [c.kp], code, why);
  };
  const clientRefuses = async (M: RM) => { try { assertRelayPinned((await acct(M.relayCfg)) as Buffer, policy); return null; } catch (e: any) { return String(e.message); } };

  // helpers for relay-cfg copies (surfnet_setAccount): a fresh account owned by the relay program holding a live cfg's bytes with a field changed
  const setAcct = async (k: PublicKey, data: Buffer, owner: PublicKey) => {
    const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
      params: [k.toBase58(), { lamports: Number(await rentFor(data.length)), data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
    const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
  };
  // in place (same key, PDA chain intact): the cfg the vault sees is the live relay's, so only the changed byte can refuse it (a copy at a new key would hit verifyPda3, 1058)
  const cfgRewrite = async (M: RM, byte: number, val: number) => {
    const live = Buffer.from((await acct(M.relayCfg)) as Buffer); const was = live[byte]; live[byte] = val; await setAcct(M.relayCfg, live, FR); return { k: M.relayCfg, was };
  };
  // ================= S: the relay's source is pinned (r2 #1 HIGH). Every block builds its own market + relay.
  { const M = await mkRelayMarket();
    let ok = false, why = "";
    try { await mkVault(M, { allowOutside: true }); ok = true; } catch (e: any) { why = `refused ${errCode(e) ?? errText(e).slice(0, 120)}`; }
    check("S0.canonical-source-and-guardian-lands", ok, `relay: source owned by the allowlisted program (entry 2 of 3), guardian = the root's: InitVault ${ok ? "landed" : why}`);
    const c = await clientRefuses(M); check("S0b.client-accepts-canonical-relay", c === null, `assertRelayPinned: ${c ?? "accepted"}`); }
  const evil = Keypair.generate().publicKey; // the creator's own program id: any account it owns can look like a Pyth price account
  // FeedRelay v3 cannot be initialised on a source the relay root does not pin (RegisterSource refuses a foreign owner with 975), and the owner
  // check in LTV runs after verifyPda3, so the self-owned-source relay is the live v3 cfg (same key, PDA chain intact) rewritten in place with
  // its pinned sourceOwner (bytes 104..136) = the creator's program id.
  { const M = await mkRelayMarket(); const live = Buffer.from((await acct(M.relayCfg)) as Buffer); evil.toBuffer().copy(live, 104); await setAcct(M.relayCfg, live, FR); const M1 = M;
    await badInit("S1.self-owned-source-refused", M1, { allowOutside: true }, LERR.badSource,
      `allowOutside vault whose relay source is a Pyth-format account owned by ${evil.toBase58().slice(0, 6)}… (creator's own program): the creator would set the mark, smoothed only by the EWMA`);
    const c = await clientRefuses(M1); check("S1b.client-refuses-self-owned-source", c !== null && /allowlist/.test(c), `assertRelayPinned: ${c ?? "ACCEPTED"}`); }
  { const M = await mkRelayMarket({ guardian: eve.publicKey });
    await badInit("S2.foreign-guardian-refused", M, { allowOutside: true }, LERR.badGuardian, "relay whose guardian (the halt key) is a creator-held key, not the root's oracle guardian");
    const c = await clientRefuses(M); check("S2b.client-refuses-foreign-guardian", c !== null && /guardian/.test(c), `assertRelayPinned: ${c ?? "ACCEPTED"}`); }
  { const M = await mkRelayMarket({ maxSourceAge: 3_600n });
    await badInit("S3.source-age-beyond-canonical-refused", M, { allowOutside: true }, LERR.badTerms, "relay accepting a Pyth price up to 3,600 s old (canonical: 60 s)");
    const c = await clientRefuses(M); check("S3b.client-refuses-long-source-age", c !== null && /maxSourceAge/.test(c), `assertRelayPinned: ${c ?? "ACCEPTED"}`); }
  { const M = await mkRelayMarket({ maxConfBps: 5_000n });
    await badInit("S4.source-confidence-beyond-canonical-refused", M, { allowOutside: true }, LERR.badTerms, "relay accepting a price with a 50% confidence interval (canonical: 200 bps)");
    const c = await clientRefuses(M); check("S4b.client-refuses-wide-confidence", c !== null && /maxConfBps/.test(c), `assertRelayPinned: ${c ?? "ACCEPTED"}`); }

  { const M = await mkRelayMarket();
    await badInit("S5.rc-with-foreign-dial-authority-refused", M, { allowOutside: true }, LERR.badDialAuth,
      "RC whose riskAuth (the SetDials key: lambda up to 10x, tiers) is eve, not the root's dialAuth: she could raise the LP's size past the 10% junior floor (r2 low)", eve.publicKey);
    const rcBytes = (await acct((await mkRc(M.market, Keypair.generate().publicKey, RP, eve.publicKey)).cfg)) as Buffer; let msg = "";
    try { assertDialAuthority(rcBytes, policy); } catch (e: any) { msg = String(e.message); }
    check("S5b.client-refuses-foreign-dial-authority", /not the protocol/.test(msg), `assertDialAuthority: ${msg.slice(0, 90) || "ACCEPTED"}`); }

  // ================= V: LTV v4 refuses a FeedRelay cfg that is not the v3 layout / not a Pyth V2 source (1124 / 1120). The live v3 cfg is rewritten in place
  // (same key, so verifyPda3 and every later check see the real relay) with one byte changed: the version or source-type check is the only thing that can refuse it.
  { const M = await mkRelayMarket(); const { k, was } = await cfgRewrite(M, 4, 2);
    await badInit("V1.relay-cfg-v2-refused", M, { allowOutside: true, relayCfg: k }, LERR.badRelayVer, `the live relay cfg (version byte was ${was}) rewritten in place with byte 4 = 2 (the old relay layout, no relay root): InitVault must refuse`); }
  { const M = await mkRelayMarket(); const { k, was } = await cfgRewrite(M, 5, 3);
    await badInit("V2.relay-switchboard-refused", M, { allowOutside: true, relayCfg: k }, LERR.badSource, `the live relay cfg (sourceType was ${was}) rewritten in place with byte 5 = 3 (Switchboard): InitVault must refuse (only Pyth V2 sources are canonical)`); }

  // ================= shared helpers for the RC-routed rows
  const coreOf = (v: VT) => ({ percolator: P, dex: DEX, lpPortfolio: v.rc.lp, mint: MINT, vault: VAULT, tokenProgram: TOKEN_PROGRAM_ID });
  const outOf = (v: VT, destTok: PublicKey) => ({ ...coreOf(v), cfg: v.cfg, ltvPda: v.pda, riskProgram: RP, riskCfg: v.rc.cfg, rcPda: v.rc.pda, market: v.M.market, destTok });
  const lpOf = async (v: VT) => parsePortfolio(await acct(v.rc.lp));
  const vOf = async (v: VT) => { const f = await lpOf(v); return f.capital + f.totalLockedMm; };
  const cfgOf = async (v: VT) => parseLtvCfg(await acct(v.cfg));
  const jrDep = (v: VT, amount: bigint) => ltv.depositJunior(LP_ID, { ...coreOf(v), cfg: v.cfg, juniorOwner: creator.publicKey, tok: creatorTok, amount });
  const jrWd = (v: VT, amount: bigint) => ltv.withdrawJunior(LP_ID, { ...outOf(v, creatorTok), juniorOwner: creator.publicKey, amount });
  const refreshLp = (v: VT) => refreshLeg(P, { dex: DEX, market: v.M.market, portfolio: v.rc.lp });
  const srDep = async (v: VT, who: Keypair, tok: PublicKey, amount: bigint) => {
    const h = await newAcct(LP_ID, SHARE_SIZE);
    await send([h.ix, ltv.depositSenior(LP_ID, { ...coreOf(v), cfg: v.cfg, holder: h.kp.publicKey, holderSigns: true, depositor: who.publicKey, depositorTok: tok, amount, market: v.M.market })], [who, h.kp]);
    return h.kp.publicKey;
  };
  const req = (v: VT, holder: PublicKey, who: Keypair, shares: bigint) => ltv.requestRedeem(LP_ID, { cfg: v.cfg, holder, owner: who.publicKey, lpPortfolio: v.rc.lp, shares });
  const exec = (v: VT, holder: PublicKey, who: Keypair, tok: PublicKey) => ltv.execRedeem(LP_ID, { ...outOf(v, tok), holder, owner: who.publicKey });
  const mkTaker = async (cap: bigint) => {
    const kp = Keypair.generate(); const tok = await tokFor(kp.publicKey, cap); const p = await newAcct(P, PORTFOLIO_SIZE);
    await send([p.ix, initPortfolio(P, { dex: DEX, portfolio: p.kp.publicKey, owner: kp.publicKey }), depositCollateral(P, V, { portfolio: p.kp.publicKey, depositor: kp.publicKey, sourceToken: tok, amount: cap })], [p.kp, kp]);
    return { kp, pfl: p.kp.publicKey, tok };
  };
  type TK = Awaited<ReturnType<typeof mkTaker>>;
  const rcTrade = (v: VT, t: TK, buys: boolean, qty: bigint) => rc.trade(RP, { cfg: v.rc.cfg, percolator: P, dex: DEX, market: v.M.market, lpPortfolio: v.rc.lp, rcPda: v.rc.pda, takerPortfolio: t.pfl, takerOwner: t.kp.publicKey, takerBuys: buys, qty });
  const rcCounters = async (v: VT) => { const b = await acct(v.rc.cfg); return { rcL: b.readBigUInt64LE(440), rcS: b.readBigUInt64LE(448) }; };
  const code = async (ixs: TransactionInstruction[], signers: Keypair[]) => { try { await send(ixs, signers); return "LANDED"; } catch (e: any) { return String(errCode(e) ?? errText(e).replace(/\s+/g, " ").slice(0, 200)); } };

  // ================= X (r2 #2, named residual R26) setup: bob (senior $1,000) requests, THEN mallory opens an RC-routed hedged pair
  const MX = await mkRelayMarket(); const VX = await mkVault(MX);
  await send([jrDep(VX, 2000n * U)], [creator]);
  const bobH = await srDep(VX, bob, bobTok, 1000n * U);
  await send([req(VX, bobH, bob, parseShare(await acct(bobH)).shares)], [bob]);
  const tReqX = (await slotNow()) + 152n;
  const mA = await mkTaker(10_000n * U), mB = await mkTaker(10_000n * U);
  const vX0 = await vOf(VX); const mkX = parseMarket(await acct(MX.market)).markPrice; const N0 = rc.nCap(vX0, 30_000n, mkX);
  const rA = await code([rcTrade(VX, mA, true, N0)], [mA.kp]);
  const rB = await code([refreshLp(VX), rcTrade(VX, mB, false, N0)], [mB.kp]);
  { const f = await lpOf(VX); const k = await rcCounters(VX); const flat = f.legs.every((l) => l.sideName === "flat");
    check("X0.rc-routed-hedged-pair-lp-flat-W-eq-N", rA === "LANDED" && rB === "LANDED" && flat && k.rcL >= N0 && k.rcS >= N0,
      `mallory (A buys ${N0 / U} units, B sells ${N0 / U} units, both through RC Trade) with the LP flat: rcL=${k.rcL} rcS=${k.rcS} => W=${(k.rcL > k.rcS ? k.rcL : k.rcS) / U} units vs N(V=${usd(await vOf(VX))}) = ${rc.nCap(await vOf(VX), 30_000n, mkX) / U}; A ${rA}, B ${rB}`); }
  { const r1 = await code(syncStaleRecords(RP, { riskCfg: VX.rc.cfg, market: MX.market, takerPortfolios: [mA.pfl, mB.pfl] }), []); const k = await rcCounters(VX);
    check("X1.syncrec-lands-but-does-not-clear-a-live-pair", r1 === "LANDED" && k.rcL >= N0, `client syncStaleRecords (r2 #4): SyncRec(A, B) ${r1}; both legs are live so rcL stays ${k.rcL}`); }
  const vX1 = await vOf(VX); const feesX = vX1 - vX0;
  check("X5.cost-of-the-freeze-is-paid-to-the-vault", feesX > 0n && feesX * 100n / vX0 <= 25n, `mallory's open fees and spread went into the vault: V ${usd(vX0)} -> ${usd(vX1)} = +${usd(feesX)} (${(feesX * 1000n / vX0) / 10n}.${(feesX * 1000n / vX0) % 10n}% of V; margin comes back on unwind; no time limit while she holds)`);

  // ================= E (r2 #4): a stale oracle must not trap seniors (exit liveness, spec R27)
  const ME = await mkRelayMarket({ maxStaleness: 40n }); const VE = await mkVault(ME);
  await send([jrDep(VE, 1500n * U)], [creator]);
  const carolH = await srDep(VE, carol, carolTok, 1000n * U);
  { const eT = await mkTaker(5_000n * U);
    await writeSource(ME.src, params.initPrice); await send([crankIx(ME)], []);
    await send([rcTrade(VE, eT, true, 10n * U)], [eT.kp]);
    await send([req(VE, carolH, carol, parseShare(await acct(carolH)).shares)], [carol]); }
  const tReqE = (await slotNow()) + 152n;

  await waitUntil(tReqX > tReqE ? tReqX : tReqE);
  // ----- X rows after the cooldown
  if (LANE) { const h0 = parseShare(await acct(bobH)); const t0 = await tokBal(bobTok); const c2 = await code([exec(VX, bobH, bob, bobTok)], [bob]); const paid = (await tokBal(bobTok)) - t0;
    check("X2.lane-senior-exit-over-a-hedged-pair-lands", c2 === "LANDED" && paid === h0.reqValue && h0.reqValue > 900n * U, `exit lane (RC-LTV-1 gate 1): bob's ExecRedeem of $1,000 with W = N (LP flat): ${c2}, paid ${usd(paid)} = request ${usd(h0.reqValue)} (r3 veto 1 closed: the RC records gate does not apply to seniors)`); }
  else { const c2 = await code([exec(VX, bobH, bob, bobTok)], [bob]);
    check("X2.senior-exit-above-headroom-refused-1029", c2 === String(RERR.oiLock), `bob's ExecRedeem of $1,000 (cooldown elapsed, V ${usd(await vOf(VX))} >= C): ${c2} (want ${RERR.oiLock} = the declared W <= N(C_after) lock; SyncRec cannot clear a live pair)`); }
  { const f = await lpOf(VX); const k = await rcCounters(VX); const w = k.rcL > k.rcS ? k.rcL : k.rcS; const v = f.capital + f.totalLockedMm;
    const hr = lpExitHeadroom(v, w, 30_000n, mkX, rc.nCap);
    check("X3.headroom-is-the-exact-exit-limit-0", LANE ? hr === 0n : hr > 2n * U, `client lpExitHeadroom: V ${usd(v)}, W ${w / U} units, λ 3, mark ${usd(mkX)} => ${usd(hr)} may leave the LP`);
    if (LANE) { // bob (VX's only senior) left on the exit lane in X2: no live senior share is left, so the junior takes the lane too
      const one = await code([jrWd(VX, 1n * U)], [creator]);
      check("X3a.lane-junior-exits-once-no-live-senior-is-left", hr === 0n && one === "LANDED", `records headroom ${usd(hr)} (W > N); creator WithdrawJunior $1: ${one} (want LANDED: S = dead shares only, gate 1; findings3 K2 keeps 1029 while a senior remains)`);
    } else {
    const over = await code([jrWd(VX, hr + 1n * U)], [creator]);
    check("X3a.one-dollar-over-headroom-refused-1029", over === String(RERR.oiLock), `creator WithdrawJunior ${usd(hr + 1n * U)} (headroom + $1): ${over} (want ${RERR.oiLock})`);
    const under = await code([jrWd(VX, hr - 1n * U)], [creator]);
    check("X3b.one-dollar-under-headroom-lands", under === "LANDED", `creator WithdrawJunior ${usd(hr - 1n * U)} (headroom - $1): ${under}`); } }
  { await send([jrDep(VX, 1500n * U)], [creator]); // the escape: added capital frees one dollar per dollar (mallory must pay ~12% of it again, and post more margin, to re-lock)
    const c4 = await code([exec(VX, bobH, bob, bobTok)], [bob]);
    if (LANE) check("X4.lane-request-already-paid", c4 === String(LERR.noRequest), `exit lane: bob was paid in X2, so ExecRedeem again: ${c4} (want ${LERR.noRequest} noRequest)`);
    else check("X4.junior-top-up-frees-the-senior-exit", c4 === "LANDED", `creator +$1,500 junior, bob's ExecRedeem: ${c4} (V ${usd(await vOf(VX))})`); }
  // ----- E1
  { const h0 = parseShare(await acct(carolH)); const t0 = await tokBal(carolTok); const mE = parseMarket(await acct(ME.market));
    const age = BigInt(await slotNow()) - BigInt(mE.lastOracleSlot);
    const c = await code([refreshLp(VE), exec(VE, carolH, carol, carolTok)], [carol]); const t1 = await tokBal(carolTok);
    check("E1.senior-exit-lands-on-a-stale-oracle-at-par", age > 40n && c === "LANDED" && t1 - t0 === h0.reqValue && h0.reqValue > 900n * U,
      `oracle age ${age} > maxStaleness 40, LP open: carol's ExecRedeem ${c}, received ${usd(t1 - t0)} = request-time value ${usd(h0.reqValue)} (worse-of(request, now) at par: V >= C). Deposits and junior exits refuse here (F3/F4); exits stay live (R27)`); }

  { const rcBytes = (await acct(VX.rc.cfg)) as Buffer; let ok = "";
    try { assertDialAuthority(rcBytes, policy); } catch (e: any) { ok = String(e.message); }
    check("D1.client-accepts-the-root-dial-authority", ok === "", `assertDialAuthority on the live vault's RC (riskAuth = the root's dialAuth): ${ok === "" ? "accepted" : ok}`); }

  await conservation("Z.conservation-end");
  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ ltv: LP_ID.toBase58(), risk: RP.toBase58(), rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLTV FINDINGS2 E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nLTV FINDINGS2 E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
