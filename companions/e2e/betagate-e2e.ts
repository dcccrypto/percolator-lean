/**
 * L2 e2e (BetaGate): our BetaGate companion + the launcher WITH the gate hook (Variants/GateLauncher) next to Toly's deployed Lean stack
 * (UNMODIFIED, certified six ELFs: d8dee78 by default, the a653dcf set via e2e/e2e-on-core.sh; each run log names its set) on a local surfpool simnet. Uses Toly's percolator-cli builders/parsers for every Core instruction.
 *
 * Env: SOLANA_RPC_URL, V2_MANIFEST (Toly deploy manifest), BETAGATE_ID, LAUNCHER_ID, HOME (isolated; funder = $HOME/.config/solana/id.json),
 *      OUT_JSON (results file). Exit 1 on any failed assertion.
 * Spec: ~/orch-lab/kb/lean/specs/beta-gate.md (G1-G4, RED rows, GREEN rows).
 */
import fs from "node:fs";
import crypto from "node:crypto";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction } from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, getAccount } from "@solana/spl-token";
import { deriveDexVault, deriveOracleAuth } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { parseDex, parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { LEAN_CODE } from "../../work/percolator-cli-local/src/lean/abi.js";
// the frozen launcher clients the hook is generated against (beta-gate/base): v3 @ ea35ca1 (default, ships) or v2 @ 3b8ac89 (LAUNCHER_V=2)
import * as LC2 from "../beta-gate/base/launcher.v2-3b8ac89.js";
import * as LC3 from "../beta-gate/base/launcher.v3-ea35ca1.js";
// LAUNCHER_V=5: the shipped launcher (Companions/Launcher.lean v5, hook merged) and its live client
import * as LC5 from "../client/launcher.js";
import {
  GATE_CFG_SIZE, PERMIT_SIZE, GERR, LERR_GATE_MISMATCH, derivePermit, initGate, grantPermit, revokePermit, setCaps, setOpen, renounce, recordLaunch,
  withGatePin, withGate, parseGateCfg, parsePermit, Caps,
} from "../client/betagate.js";

const LV = process.env.LAUNCHER_V === "2" ? 2 : ["5", "6", "7", "8", "9", "10"].includes(process.env.LAUNCHER_V ?? "") ? 5 : 3; // 5 = the live client (v7 since council lean-launcher-r3)
const V7 = ["7", "8", "9", "10"].includes(process.env.LAUNCHER_V ?? ""); // v7/v8/v9 InitLauncher: + FeedRegistry account (11 accounts, 264 B data)
const LC: any = LV === 2 ? LC2 : LV === 5 ? LC5 : LC3;
const { LAUNCHER_CFG_SIZE, MARKET_RECORD_SIZE, deriveSplitPda, initLauncher, launchMarket, parseLauncherCfg, parseMarketRecord } = LC;
type LaunchParams = LC3.LaunchParams;
const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const GATE = new PublicKey(process.env.BETAGATE_ID!), LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const BUF_COOLDOWN = 0n, BUF_DELAY = 300n;
const [VAULT] = deriveDexVault(P, DEX);
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
const tokBal = async (k: PublicKey) => (await getAccount(conn, k, "confirmed")).amount;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
async function cuOf(sig: string) {
  for (let i = 0; i < 20; i++) { const t = await conn.getTransaction(sig, { commitment: "confirmed", maxSupportedTransactionVersion: 0 }); if (t?.meta) return t.meta.computeUnitsConsumed ?? 0; await new Promise((r) => setTimeout(r, 250)); }
  return 0;
}
/** expect the transaction to fail with custom program error `code` (from the top-level program or a CPI'd one). */
async function expectFail(id: string, ixs: TransactionInstruction[], signers: Keypair[], code: number, why: string) {
  try {
    await send(ixs, signers);
    check(id, false, `${why}: LANDED, expected error ${code}`);
  } catch (e: any) {
    const msg = `${e?.message ?? e} ${(e?.logs ?? e?.transactionLogs ?? []).join(" ")}`;
    const m = /custom program error: 0x([0-9a-f]+)/i.exec(msg);
    const got = m ? parseInt(m[1], 16) : null;
    check(id, got === code, `${why}: refused with ${got ?? "non-custom error: " + msg.slice(0, 160)} (want ${code})`);
  }
}
/** the transaction must not land (a builtin, non-custom error is fine); returns whether it landed */
async function landed(ixs: TransactionInstruction[], signers: Keypair[]) { try { await send(ixs, signers); return true; } catch { return false; } }
const rentFor = async (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
/** Dex-level 5-bucket conservation (Toly's invariant): SPL vault == V and V == C + I + R + F + B. */
async function conservation(id: string) {
  const d = parseDex(await acct(DEX)); const spl = await tokBal(VAULT);
  const sum = d.totalCapital + d.totalInsurance + d.totalResidual + d.totalRewards + d.totalBuffer;
  check(id, spl === d.vaultBalance && sum === d.vaultBalance, `SPL ${spl} == V ${d.vaultBalance} == C+I+R+F+B ${sum} (F=${d.totalRewards})`);
  return d;
}

async function main() {
  console.log(`betagate e2e (launcher v${LV}): RPC ${RPC} core ${P.toBase58()} dex ${DEX.toBase58()} gate ${GATE.toBase58()} launcher ${LP.toBase58()}`);

  // ---------------- C0: Core ELF on chain == Toly's certified bytes (no Core change)
  {
    const prog = await acct(P); const pd = new PublicKey(prog.subarray(4, 36)); const pdd = await acct(pd);
    const want = (process.env.UB_PINS ? JSON.parse(fs.readFileSync(process.env.UB_PINS, "utf8")).code.percolator : LEAN_CODE.percolator) as { len: number; sha256: string }; const elf = pdd.subarray(45, 45 + want.len);
    const sha = crypto.createHash("sha256").update(elf).digest("hex");
    const tailZero = pdd.subarray(45 + want.len).every((x) => x === 0);
    check("C0.core-hash", sha === want.sha256 && tailZero, `on-chain Core programdata sha256(${want.len} B) ${sha.slice(0, 16)}… ${sha === want.sha256 ? "==" : "!="} certified ${want.sha256.slice(0, 16)}… (the run's hash-gated pins file, Core ${process.env.CORE_LABEL ?? "d8dee78"}); tail zero ${tailZero}`);
  }
  const dex0 = await conservation("C1.conservation-start");

  const authority = Keypair.generate(), stranger = Keypair.generate(), protocolOwner = Keypair.generate();
  const creator1 = Keypair.generate(), creator2 = Keypair.generate(), creator3 = Keypair.generate(), creator4 = Keypair.generate(), creator5 = Keypair.generate();
  // the authority stands in for the Squads vault PDA (a signer account; ASSUMED equivalent), funded so it can pay permit rent itself
  await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: authority.publicKey, lamports: 1_000_000_000 })], []);
  const CAPS: Caps = { maxOiCap: 10_000_000_000n, minImBps: 1000n, maxMoveBpsCap: 100n, maxStalenessCap: 5000n, maxMarketsPerCreator: 2n, maxTradeFeeBps: 50n };

  // ---------------- G0/G1: InitGate
  const gIx = (cfgKey: PublicKey, o: Partial<{ caps: Caps; authority: PublicKey; open: boolean }> = {}) =>
    initGate(GATE, { cfg: cfgKey, authority: o.authority ?? authority.publicKey, launcher: LP, percolator: P, caps: o.caps ?? CAPS, open: o.open ?? false });
  { const bad = await newProgAcct(GATE, GATE_CFG_SIZE); await expectFail("G0.min-im-zero", [bad.ix, gIx(bad.kp.publicKey, { caps: { ...CAPS, minImBps: 0n } })], [bad.kp], GERR.badParams, "minImBps 0 is meaningless"); }
  { const bad = await newProgAcct(GATE, GATE_CFG_SIZE); await expectFail("G0.zero-authority", [bad.ix, gIx(bad.kp.publicKey, { authority: PublicKey.default })], [bad.kp], GERR.badParams, "a gate born renounced would be unusable"); }
  { const bad = await newProgAcct(GATE, GATE_CFG_SIZE); await expectFail("G0.fee-cap-over-core-max", [bad.ix, gIx(bad.kp.publicKey, { caps: { ...CAPS, maxTradeFeeBps: 1001n } })], [bad.kp], GERR.badParams, "maxTradeFeeBps 1001 > Core's 1000"); }
  const gcfg = await newProgAcct(GATE, GATE_CFG_SIZE);
  await send([gcfg.ix, gIx(gcfg.kp.publicKey)], [gcfg.kp]);
  const GCFG = gcfg.kp.publicKey;
  const g0 = parseGateCfg(await acct(GCFG));
  check("G1.init", g0.version === 1 && g0.open === 0 && g0.authority.equals(authority.publicKey) && g0.launcher.equals(LP) && g0.percolator.equals(P)
    && JSON.stringify(g0.caps, (_, v) => (typeof v === "bigint" ? v.toString() : v)) === JSON.stringify(CAPS, (_, v) => (typeof v === "bigint" ? v.toString() : v)) && g0.permitsGranted === 0n,
    `gate cfg ${GCFG.toBase58()}: closed, authority ${authority.publicKey.toBase58().slice(0, 8)}…, launcher+Core pinned, caps ${JSON.stringify(g0.caps, (_, v) => (typeof v === "bigint" ? v.toString() : v))}`);
  { const before = await acct(GCFG); const l = await landed([gIx(GCFG, { authority: stranger.publicKey, caps: { ...CAPS, maxOiCap: 1n } })], [gcfg.kp]);
    check("G1.reinit-refused", !l && (await acct(GCFG)).equals(before), `second InitGate ${l ? "LANDED" : "refused"}; cfg bytes unchanged`); }

  // ---------------- launcher cfgs: one pinned to the gate, one without a gate (current behaviour must be preserved)
  const regs = new Map<string, Keypair>();
  const lIx = (cfgKey: PublicKey, gateCfg?: PublicKey) => {
    const ix = initLauncher(LP, { cfg: cfgKey, ...(V7 ? { registry: regs.get(cfgKey.toBase58())!.publicKey, pythPushProg: Keypair.generate().publicKey } : {}), percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP, lpBps: 0n,
      authority: funder.publicKey, // v5: the launcher upgrade authority signs (older clients ignore it)
      protocolBps: 2000n, bufferBps: 1000n, minTradeFeeBps: 5n, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY, feedOwners: [] });
    return gateCfg ? withGatePin(ix, gateCfg) : ix;
  };
  const lcfgG = await newProgAcct(LP, V7 ? LC.LAUNCHER_CFG_SIZE_V7 : LAUNCHER_CFG_SIZE), lcfgN = await newProgAcct(LP, V7 ? LC.LAUNCHER_CFG_SIZE_V7 : LAUNCHER_CFG_SIZE);
  const regG = await newProgAcct(LP, LC.FEED_REGISTRY_SIZE ?? 0), regN = await newProgAcct(LP, LC.FEED_REGISTRY_SIZE ?? 0);
  regs.set(lcfgG.kp.publicKey.toBase58(), regG.kp); regs.set(lcfgN.kp.publicKey.toBase58(), regN.kp);
  await send([lcfgG.ix, ...(V7 ? [regG.ix] : []), lIx(lcfgG.kp.publicKey, GCFG)], V7 ? [lcfgG.kp, regG.kp] : [lcfgG.kp]);
  await send([lcfgN.ix, ...(V7 ? [regN.ix] : []), lIx(lcfgN.kp.publicKey)], V7 ? [lcfgN.kp, regN.kp] : [lcfgN.kp]);
  const LG = lcfgG.kp.publicKey, LN = lcfgN.kp.publicKey;
  const cG = parseLauncherCfg(await acct(LG)), cN = parseLauncherCfg(await acct(LN));
  check("L0.launcher-pins-gate", cG.betaGate.equals(GCFG) && cN.betaGate.equals(PublicKey.default) && cG.marketCount === 0n, `launcher cfg ${LG.toBase58().slice(0, 8)}… pins GateCfg ${cG.betaGate.toBase58().slice(0, 8)}…; ungated cfg pins ${cN.betaGate.toBase58().slice(0, 8)}…`);

  // ---------------- launch builder (launcher v2 + optional gate accounts)
  const BASE: LaunchParams = { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 3000n, minMm: 1000n };
  type GOpts = { cfgKey?: PublicKey; gateCfg?: PublicKey; permit?: PublicKey; noGate?: boolean; gateProg?: PublicKey };
  const mkLaunch = async (creator: Keypair, p: LaunchParams, o: GOpts = {}) => {
    const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
    const [splitPda, bump] = deriveSplitPda(LP, rec.kp.publicKey);
    const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
    const [oracleAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
    let ix = launchMarket(LP, { cfg: o.cfgKey ?? LG, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
      oracleAuth, splitPda, bump, bufBump, params: { ...p, bufferAuth: bufPool }, oracleCfg: adp.publicKey, oracleBump }); // v5: oracle pinned at launch
    if (!o.noGate) ix = withGate(ix, { gateProg: o.gateProg ?? GATE, gateCfg: o.gateCfg ?? GCFG, permit: o.permit ?? derivePermit(GATE, o.gateCfg ?? GCFG, creator.publicKey)[0] });
    return { rec, mkt, splitPda, ixs: [rec.ix, mkt.ix, ix], signers: [rec.kp, mkt.kp, creator] };
  };
  const permitOf = (c: Keypair) => derivePermit(GATE, GCFG, c.publicKey);
  const readPermit = async (c: Keypair) => parsePermit(await acct(permitOf(c)[0]));

  // ---------------- R1: gate closed, no permit  (G1 RED rows)
  { const t = await mkLaunch(creator1, BASE); await expectFail("R1.no-permit", t.ixs, t.signers, GERR.permitMissing, "gate closed and creator1 has no permit"); }

  // ---------------- G2: GrantPermit
  const grantIx = (c: Keypair, o: Partial<{ authority: PublicKey; rent: bigint; payer: PublicKey; permit: PublicKey }> = {}) => {
    const [permit, bump] = permitOf(c);
    return grantPermit(GATE, { cfg: GCFG, authority: o.authority ?? authority.publicKey, permit: o.permit ?? permit, creator: c.publicKey, payer: o.payer ?? funder.publicKey, bump, rentLamports: o.rent });
  };
  await expectFail("G2.grant-by-non-authority", [grantIx(creator1, { authority: stranger.publicKey })], [stranger], GERR.notAuthority, "a stranger signing as authority");
  await expectFail("G2.grant-underfunded-rent", [grantIx(creator1, { rent: 1000n })], [authority], GERR.badRent, "rentLamports below the 96 B rent exemption");
  await send([grantIx(creator1)], [authority]);
  { const p = await readPermit(creator1); const info = await conn.getAccountInfo(permitOf(creator1)[0], "confirmed");
    const g = parseGateCfg(await acct(GCFG));
    check("G2.grant", info!.owner.equals(GATE) && p.cfg.equals(GCFG) && p.creator.equals(creator1.publicKey) && p.marketsLaunched === 0n && p.revoked === 0 && p.bump === permitOf(creator1)[1] && g.permitsGranted === 1n && info!.lamports >= (await rentFor(PERMIT_SIZE)),
      `permit PDA ${permitOf(creator1)[0].toBase58().slice(0, 8)}… owned by the gate, creator1, marketsLaunched 0, revoked 0, rent-exempt (${info!.lamports} lamports); cfg.permitsGranted ${g.permitsGranted}`); }
  { const l = await landed([grantIx(creator1)], [authority]); check("G2.regrant-refused", !l, `second GrantPermit for creator1 ${l ? "LANDED" : "refused"}`); }
  { const l = await landed([grantIx(creator4, { permit: Keypair.generate().publicKey })], [authority]);
    check("G2.grant-wrong-pda", !l, `GrantPermit with a permit address that is not ["bgpm", cfg, creator4, bump] ${l ? "LANDED" : "refused by the runtime's PDA-signer derivation"}`); }
  await expectFail("G2.payer-aliases-creator", [grantIx(creator4, { payer: creator4.publicKey })], [authority, creator4], 109, "payer slot a duplicate of the creator (only a duplicate of the authority is accepted)");
  { // authority == payer (Squads vault pays its own permit rent): slot 4 is a duplicate of slot 1
    const before = BigInt((await conn.getBalance(authority.publicKey, "confirmed")));
    await send([grantIx(creator4, { payer: authority.publicKey })], [authority]);
    const after = BigInt((await conn.getBalance(authority.publicKey, "confirmed"))), p4 = await readPermit(creator4);
    check("G2.grant-authority-pays", p4.creator.equals(creator4.publicKey) && before - after >= 1_559_040n && before - after < 1_600_000n, `payer == authority: permit created, authority paid ${before - after} lamports (rent 1559040 + fee)`); }
  { // 1-lamport-style pre-funding griefing: someone sends lamports to the permit PDA first; the grant tops up the difference
    const [pm] = permitOf(creator5);
    await send([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: pm, lamports: 900_000 })], []);
    await send([grantIx(creator5)], [authority]);
    const info = await conn.getAccountInfo(pm, "confirmed");
    check("G2.grant-after-prefund", info!.owner.equals(GATE) && info!.lamports === 1_559_040 && (await readPermit(creator5)).creator.equals(creator5.publicKey), `PDA pre-funded with 900000 lamports does not block the grant: topped up to ${info!.lamports}`); }
  { const t = await mkLaunch(creator2, BASE, { permit: permitOf(creator1)[0] }); await expectFail("R1b.foreign-permit", t.ixs, t.signers, GERR.permitMissing, "creator2 presents creator1's permit"); }

  // ---------------- L2 GREEN: a permitted creator launches within the caps; count increments
  const bf = parseGateCfg(await acct(GCFG)), dexBeforeLaunch = await conservation("L2.conservation-before");
  const L = await mkLaunch(creator1, BASE);
  const sigGated = await send(L.ixs, L.signers);
  {
    const MKT = L.mkt.kp.publicKey, m = parseMarket(await acct(MKT)), rec = parseMarketRecord(await acct(L.rec.kp.publicKey)), p = await readPermit(creator1);
    check("L2.permitted-launch", p.marketsLaunched === 1n && p.lastLaunchSlot >= p.grantSlot && p.lastLaunchSlot > 0n && rec.creator.equals(creator1.publicKey) && rec.market.equals(MKT) && m.rewardRecipient.equals(L.splitPda) && m.maxFrontBps === 0n && m.statusName === "Active" && parseLauncherCfg(await acct(LG)).marketCount === 1n,
      `market ${MKT.toBase58().slice(0, 8)}… launched through the gated launcher: permit.marketsLaunched ${p.marketsLaunched}, launcher marketCount 1, rewardRecipient = split PDA, Active`);
  }
  { const g1 = parseGateCfg(await acct(GCFG)); check("L2.cfg-unchanged", JSON.stringify(g1, (_, v) => (typeof v === "bigint" ? v.toString() : v)) === JSON.stringify(bf, (_, v) => (typeof v === "bigint" ? v.toString() : v)), "GateCfg bytes identical before/after the launch"); }
  await conservation("L2.conservation-after");

  // ---------------- L3 caps (G2): each cap refuses with its own code; counter unchanged
  const capRow = async (id: string, p: LaunchParams, code: number, why: string, who: Keypair = creator1) => { const t = await mkLaunch(who, p); await expectFail(id, t.ixs, t.signers, code, why); };
  await capRow("L3.cap-maxOi", { ...BASE, maxOi: 20_000_000_000n }, GERR.capOi, "maxOi 20e9 > cap 10e9");
  await capRow("L3.cap-imBps", { ...BASE, imBps: 900n }, GERR.capIm, "imBps 900 < minImBps 1000 (Core accepts it: mm 500 + m 50 <= 900)");
  await capRow("L3.cap-maxMoveBps", { ...BASE, mmBps: 900n, imBps: 1200n, maxMoveBps: 150n }, GERR.capMove, "maxMoveBps 150 > cap 100 (Core accepts it with mm 900 / im 1200)");
  await capRow("L3.cap-maxStaleness", { ...BASE, maxStaleness: 9000n }, GERR.capStaleness, "maxStaleness 9000 > cap 5000 (Core max is 9000)");
  await capRow("L3.cap-tradeFeeBps", { ...BASE, tradeFeeBps: 100n }, GERR.capTradeFee, "tradeFeeBps 100 > cap 50 (launcher floor is 5, Core max 1000)");
  check("L3.counter-unchanged", (await readPermit(creator1)).marketsLaunched === 1n, "5 refused launches did not count against creator1");
  // exactly at the caps is allowed (boundaries inclusive)
  const L2b = await mkLaunch(creator1, { ...BASE, maxOi: CAPS.maxOiCap, imBps: CAPS.minImBps, maxMoveBps: 50n, maxStaleness: CAPS.maxStalenessCap, tradeFeeBps: CAPS.maxTradeFeeBps });
  await send(L2b.ixs, L2b.signers);
  check("L3.at-caps-allowed", (await readPermit(creator1)).marketsLaunched === 2n, "a launch exactly at maxOi/minIm/maxStaleness/maxTradeFee caps is allowed; marketsLaunched 2 == maxMarketsPerCreator");
  await capRow("L4.market-limit", BASE, GERR.limitReached, "third launch with maxMarketsPerCreator = 2");
  check("L4.counter-at-limit", (await readPermit(creator1)).marketsLaunched === 2n, "counter stayed at the limit");

  // ---------------- R: revoke
  await send([grantIx(creator2)], [authority]);
  await expectFail("R2.revoke-by-non-authority", [revokePermit(GATE, { cfg: GCFG, authority: stranger.publicKey, permit: permitOf(creator2)[0] })], [stranger], GERR.notAuthority, "stranger revoking");
  await send([revokePermit(GATE, { cfg: GCFG, authority: authority.publicKey, permit: permitOf(creator2)[0] })], [authority]);
  check("R2.revoked", (await readPermit(creator2)).revoked === 1, "creator2's permit revoked by the authority");
  { const t = await mkLaunch(creator2, BASE); await expectFail("R2.revoked-launch", t.ixs, t.signers, GERR.permitRevoked, "creator2 launches with a revoked permit"); }
  { const l = await landed([grantIx(creator2)], [authority]); check("R2.no-regrant-after-revoke", !l && (await readPermit(creator2)).revoked === 1, `re-granting a revoked creator ${l ? "LANDED" : "refused"} (revocation is permanent)`); }

  // ---------------- F: forged / replayed RecordLaunch (the launcher's PDA is the only authenticator)
  {
    const REC = L.rec.kp.publicKey, MKT = L.mkt.kp.publicKey, [pm] = permitOf(creator1);
    await expectFail("F1.forged-caller-wallet-signer", [recordLaunch(GATE, { cfg: GCFG, permit: pm, launcherSig: stranger.publicKey, sigIsSigner: true, record: REC, market: MKT })], [stranger], GERR.badLauncher,
      "a wallet signing in place of the launcher's PDA (replay of a real record)");
    await expectFail("F2.pda-not-signer", [recordLaunch(GATE, { cfg: GCFG, permit: pm, launcherSig: L.splitPda, sigIsSigner: false, record: REC, market: MKT })], [], GERR.badLauncher,
      "the right split PDA address but it did not sign (only the launcher program can sign it)");
    await expectFail("F3.foreign-record", [recordLaunch(GATE, { cfg: GCFG, permit: pm, launcherSig: stranger.publicKey, sigIsSigner: true, record: lcfgG.kp.publicKey, market: MKT })], [stranger], GERR.badLauncher,
      "a record not owned by the launcher (here: the launcher cfg, wrong size/magic) or not at the PDA");
    check("F4.counter-unchanged", (await readPermit(creator1)).marketsLaunched === 2n, "none of the forged calls moved creator1's counter");
  }

  // ---------------- launcher-side hook rows (pin + accounts)
  { // an attacker's own open, uncapped GateCfg cannot be substituted for the pinned one
    const evil = await newProgAcct(GATE, GATE_CFG_SIZE);
    await send([evil.ix, gIx(evil.kp.publicKey, { open: true, authority: stranger.publicKey, caps: { ...CAPS, maxOiCap: 10_000_000_000_000n, minImBps: 1n, maxMoveBpsCap: 1500n, maxStalenessCap: 9000n, maxTradeFeeBps: 1000n } })], [evil.kp]);
    const t = await mkLaunch(stranger, { ...BASE, maxOi: 20_000_000_000n }, { gateCfg: evil.kp.publicKey });
    await expectFail("H1.substituted-gate-cfg", t.ixs, t.signers, LERR_GATE_MISMATCH, "attacker-made open GateCfg passed instead of the pinned one");
  }
  { const t = await mkLaunch(creator1, BASE, { gateProg: OA }); await expectFail("H2.wrong-gate-program", t.ixs, t.signers, LERR_GATE_MISMATCH, "gateProg is not the program that owns the pinned GateCfg"); }
  { const t = await mkLaunch(creator1, BASE, { noGate: true }); const l = await landed(t.ixs, t.signers); check("H3.gate-accounts-omitted", !l, `a launch under a gated launcher cfg without the gate accounts ${l ? "LANDED" : "refused"}`); }
  { // current behaviour preserved: a launcher cfg with no gate pin launches with the old 9 accounts
    const t = await mkLaunch(stranger, BASE, { cfgKey: LN, noGate: true });
    const sigPlain = await send(t.ixs, t.signers);
    check("H4.ungated-launcher-unchanged", parseLauncherCfg(await acct(LN)).marketCount === 1n, "a launcher cfg without a gate pin launches exactly as before (9 accounts), gate untouched");
    // birth parity: the gated market is byte-for-byte the same Core market as an ungated one (same params), except identity fields
    const mg = parseMarket(await acct(L.mkt.kp.publicKey)), mp = parseMarket(await acct(t.mkt.kp.publicKey));
    const same = ["imBps", "mmBps", "liqFeeBps", "tradeFeeBps", "maxMoveBps", "maxOi", "maxStaleness", "minMm", "maxFrontBps", "statusName", "markPrice"].every((k) => (mg as any)[k] === (mp as any)[k]);
    check("H5.birth-parity", same && mg.rewardAccrued === 0n && mp.rewardAccrued === 0n, "a gated launch creates the same Core market (risk params, status, price, maxFrontBps 0) as an ungated launch");
    const cg = await cuOf(sigGated), cp = await cuOf(sigPlain);
    check("H6.cu-cost", cg > 0 && cp > 0 && cg < 200_000 && cg - cp < 60_000, `compute units: gated launch ${cg} vs ungated ${cp} (gate CPI + permit/market checks add ${cg - cp}); default 200k limit not exceeded`);
  }

  // ---------------- S: SetCaps / SetOpen by the authority only
  await expectFail("S1.setcaps-by-non-authority", [setCaps(GATE, { cfg: GCFG, authority: stranger.publicKey, caps: { ...CAPS, maxOiCap: 1n } })], [stranger], GERR.notAuthority, "stranger tuning the caps");
  await expectFail("S1b.setcaps-invalid", [setCaps(GATE, { cfg: GCFG, authority: authority.publicKey, caps: { ...CAPS, minImBps: 0n } })], [authority], GERR.badParams, "invalid caps rejected");
  await send([setCaps(GATE, { cfg: GCFG, authority: authority.publicKey, caps: { ...CAPS, maxOiCap: 5_000_000_000n, maxMarketsPerCreator: 3n } })], [authority]);
  check("S2.setcaps", (await parseGateCfg(await acct(GCFG))).caps.maxOiCap === 5_000_000_000n, "authority lowered maxOiCap to 5e9 and raised the per-creator limit to 3");
  await capRow("S2.new-cap-applies", BASE, GERR.capOi, "creator1 (permit 2/3) launches maxOi 10e9 under the new cap 5e9");
  await send([setCaps(GATE, { cfg: GCFG, authority: authority.publicKey, caps: { ...CAPS, maxMarketsPerCreator: 3n } })], [authority]);
  { const t = await mkLaunch(creator1, BASE); await send(t.ixs, t.signers); check("S2.limit-raised", (await readPermit(creator1)).marketsLaunched === 3n, "caps restored, limit 3: creator1's third launch counted (3/3)"); }

  await expectFail("O1.setopen-by-non-authority", [setOpen(GATE, { cfg: GCFG, authority: stranger.publicKey, open: true })], [stranger], GERR.notAuthority, "stranger opening the gate");
  await send([setOpen(GATE, { cfg: GCFG, authority: authority.publicKey, open: true })], [authority]);
  check("O1.open", parseGateCfg(await acct(GCFG)).open === 1, "authority set open = 1");
  { const t = await mkLaunch(creator3, BASE); await send(t.ixs, t.signers);
    const info = await conn.getAccountInfo(permitOf(creator3)[0], "confirmed");
    check("O2.open-launch-without-permit", info === null && parseLauncherCfg(await acct(LG)).marketCount === 4n, "open gate: creator3 (no permit, none created) launches within caps"); }
  await capRow("O3.caps-still-enforced-when-open", { ...BASE, maxOi: 20_000_000_000n }, GERR.capOi, "open gate still refuses maxOi over the cap (G2 regardless of open)", creator3);
  await capRow("O3b.fee-cap-when-open", { ...BASE, tradeFeeBps: 100n }, GERR.capTradeFee, "open gate still refuses tradeFeeBps over the cap", creator3);
  { const t = await mkLaunch(creator2, BASE); await send(t.ixs, t.signers); const p2 = await readPermit(creator2);
    check("O3c.open-ignores-revocation", p2.revoked === 1 && p2.marketsLaunched === 1n, "open means anyone within caps: revoked creator2 launches; its existing permit still counts (revoked 1, marketsLaunched 1)"); }
  await expectFail("O3d.setopen-invalid-value", [setOpen(GATE, { cfg: GCFG, authority: authority.publicKey, open: 2 as any })], [authority], GERR.badParams, "open must be 0 or 1");
  await send([setOpen(GATE, { cfg: GCFG, authority: authority.publicKey, open: false })], [authority]);
  { const t = await mkLaunch(creator3, BASE); await expectFail("O4.closed-again", t.ixs, t.signers, GERR.permitMissing, "gate closed again: creator3 refused"); }

  // ---------------- Z: Renounce (GA freeze): nothing mutates the cfg or permits again; launches still work for permitted creators
  await expectFail("Z0.renounce-by-non-authority", [renounce(GATE, { cfg: GCFG, authority: stranger.publicKey })], [stranger], GERR.notAuthority, "stranger renouncing");
  await send([grantIx(creator3)], [authority]); // creator3 gets a permit before the freeze
  await send([renounce(GATE, { cfg: GCFG, authority: authority.publicKey })], [authority]);
  check("Z1.renounced", parseGateCfg(await acct(GCFG)).authority.equals(PublicKey.default), "authority := 0");
  const frozen = await acct(GCFG), frozenPermit = await acct(permitOf(creator1)[0]);
  await expectFail("Z2.setcaps-after-renounce", [setCaps(GATE, { cfg: GCFG, authority: authority.publicKey, caps: { ...CAPS, maxOiCap: 1n } })], [authority], GERR.notAuthority, "the old authority tuning the caps after Renounce");
  await expectFail("Z3.setopen-after-renounce", [setOpen(GATE, { cfg: GCFG, authority: authority.publicKey, open: true })], [authority], GERR.notAuthority, "the old authority opening the gate after Renounce");
  await expectFail("Z4.grant-after-renounce", [grantIx(creator2, { authority: authority.publicKey })], [authority], GERR.notAuthority, "granting a permit after Renounce");
  await expectFail("Z5.revoke-after-renounce", [revokePermit(GATE, { cfg: GCFG, authority: authority.publicKey, permit: permitOf(creator1)[0] })], [authority], GERR.notAuthority, "revoking after Renounce");
  await expectFail("Z5b.renounce-twice", [renounce(GATE, { cfg: GCFG, authority: authority.publicKey })], [authority], GERR.notAuthority, "second Renounce");
  { const l = await landed([renounce(GATE, { cfg: GCFG, authority: PublicKey.default })], []); check("Z5c.zero-key-authority", !l, `the all-zero key as the authority account ${l ? "LANDED" : "refused"} (it can never sign, and the program also rejects it)`); }
  check("Z6.frozen-bytes", (await acct(GCFG)).equals(frozen) && (await acct(permitOf(creator1)[0])).equals(frozenPermit), "GateCfg and creator1's permit are byte-identical after the refused mutations");
  { const t = await mkLaunch(creator3, BASE); await send(t.ixs, t.signers);
    check("Z7.permitted-launch-after-renounce", (await readPermit(creator3)).marketsLaunched === 1n, "a permitted creator still launches after Renounce (counters are not admin state)"); }

  // ---------------- G4: the gate never touches funds; Core conservation unchanged by the whole gate flow
  {
    const accs = await conn.getProgramAccounts(GATE, { commitment: "confirmed" });
    const kinds = accs.map((a) => `${a.account.data.length}:${a.account.data.readUInt32LE(0).toString(16)}`);
    const okKinds = accs.every((a) => (a.account.data.length === GATE_CFG_SIZE && a.account.data.readUInt32LE(0) === 0x54414742) || (a.account.data.length === PERMIT_SIZE && a.account.data.readUInt32LE(0) === 0x4d504742));
    const tokenOwned = (await conn.getTokenAccountsByOwner(GATE, { programId: TOKEN_PROGRAM_ID }, "confirmed")).value.length;
    check("G4.no-funds", okKinds && tokenOwned === 0, `gate program owns ${accs.length} accounts, all GateCfg/CreatorPermit (${[...new Set(kinds)].join(",")}); 0 token accounts owned by the gate`);
  }
  const dexEnd = await conservation("Z.conservation-end");
  check("Z.core-money-untouched", dexEnd.vaultBalance === dex0.vaultBalance && dexEnd.totalCapital === dex0.totalCapital && dexEnd.totalRewards === dex0.totalRewards, `Dex V ${dex0.vaultBalance}->${dexEnd.vaultBalance}, C ${dex0.totalCapital}->${dexEnd.totalCapital}, F ${dex0.totalRewards}->${dexEnd.totalRewards}: launching through the gate moves no Core money`);
  void dexBeforeLaunch; void MARKET_SIZE;

  const failed = rows.filter((x) => !x.ok).length;
  const res = { gate: GATE.toBase58(), launcher: LP.toBase58(), gateCfg: GCFG.toBase58(), rows, passed: rows.length - failed, failed };
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify(res, null, 1));
  console.log(`\nBETAGATE E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBETAGATE E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
