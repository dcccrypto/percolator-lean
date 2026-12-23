/**
 * launcher guard rows GC (lane checklist-launcher, PROD-052 item 4): checkDestTok, vaultState, the Core-CPI return checks and the guards and branches of
 * handleDistribute (the fee split: protocol / buffer / LP / creator). Every row is SIMULATE-ONLY (nothing lands; rows do not depend on each other).
 *
 * State: one real cfg (InitLauncher), one real launched market with real trade fees accrued in Core (so the dex F bucket and the SPL vault hold the
 * tokens a claim pays). Each scenario then writes COPIES of the record and the Core market (surfnet_setAccount, new keys) with the fields the row needs
 * (heldLp, lastLpSlot, bps snapshot, rewardAccrued, status, lpPortfolio, rewardRecipient = the copy's own split PDA), fresh raw SPL token accounts for the
 * three destinations and, when bound, a raw PercolatorVault account (owner = cfg.vaultProg) pointing at a real Core portfolio. The Distribute is simulated
 * with `includeAccounts` and the post-state of record / market / token accounts / LP portfolio is asserted EXACTLY against the plan in
 * Companions/Launcher.lean (planProtocol .. planHeld, bpsShare, dripPay), so a branch that decides who is paid what changes a balance.
 * Env as launcher-e2e.ts (SOLANA_RPC_URL, V2_MANIFEST, LAUNCHER_ID, HOME, OUT_JSON).
 * Not covered here (reason in ci/launcher-mutants-equivalent.tsv): the `rc == 0` checks after the three Core CPIs, and the birthMismatch re-read in Distribute.
 */
import fs from "node:fs";
import {
  Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, sendAndConfirmTransaction,
} from "@solana/web3.js";
import { TOKEN_PROGRAM_ID, createAccount as createTokAccount, mintTo } from "@solana/spl-token";
import { deriveDexVault, initPortfolio, depositCollateral, trade } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { parseMarket, parsePortfolio } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { MARKET_SIZE, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { deriveInsPool } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { deriveOracleAuth } from "../../work/percolator-cli-local/src/lean/instructions.js";
import {
  LAUNCHER_CFG_SIZE_V7, MARKET_RECORD_SIZE, LERR, deriveSplitPda, initLauncher, launchMarket, distribute, parseLauncherCfg, parseMarketRecord,
  LaunchParams, FEED_REGISTRY_SIZE, PYTH_PUSH_PROGRAM,
} from "../client/launcher.js";

const RPC = process.env.SOLANA_RPC_URL!;
const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const BUF_COOLDOWN = 0n, BUF_DELAY = 300n;
const [VAULT] = deriveDexVault(P, DEX);
const V = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));

type Row = { id: string; ok: boolean; detail: string };
const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const acct = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))?.data as Buffer;
async function send(ixs: TransactionInstruction[], signers: Keypair[]) {
  return sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...signers.filter((s) => !s.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
}
async function rentFor(n: number) { return conn.getMinimumBalanceForRentExemption(n); }
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
async function setRawAccount(key: PublicKey, owner: PublicKey, data: Buffer, lamports = 10_000_000) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "surfnet_setAccount",
    params: [key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }] }) });
  const j: any = await r.json(); if (j.error) throw new Error(`surfnet_setAccount: ${JSON.stringify(j.error)}`);
}

// ---- Companions/Launcher.lean offsets
const CF = { vaultProg: 416, lpBps: 448, minLpLockup: 456, lpDripSlots: 464, protocolOwner: 104 };
const RC = { splitBump: 4, cfg: 8, market: 40, creator: 72, marketId: 104, protocolBps: 112, cumProtocol: 120, bufferBps: 160, lpPortfolio: 208, lpBps: 240, heldLp: 256, lastLpSlot: 264 };
const MK = { status: 4, rewardAccrued: 304, rewardRecipient: 312 };
const PV = { size: 304, magic: 0x544c5650, vaultPortfolio: 72, totalShares: 152 };
const DEAD_PV_SHARES = 1_000n, LP_MIN_LIVE_SHARES = 100_000n;
// ---- the plan (Launcher.lean planProtocol .. planCreator)
const bpsShare = (a: bigint, b: bigint) => (a / 10000n) * b + ((a % 10000n) * b) / 10000n;
const dripPay = (x: bigint, num: bigint, den: bigint) => (num === 0n ? 0n : x <= den ? x : (x / den) * num + ((x % den) * num) / den);
function plan(a: bigint, held: bigint, pb: bigint, bb: bigint, lb: bigint, o: { bufOk: boolean; vs: number; num: bigint; w: bigint }) {
  const toProto = !o.bufOk && o.vs !== 2, lpOk = o.vs === 2, bucket = held + bpsShare(a, lb);
  const p = o.bufOk ? bpsShare(a, pb) : bpsShare(a, pb) + bpsShare(a, bb), b = o.bufOk ? bpsShare(a, bb) : 0n;
  const l = toProto ? 0n : lpOk ? dripPay(bucket, o.num, o.w) : 0n, x = toProto ? bucket : 0n;
  const heldNew = toProto ? 0n : lpOk ? bucket - dripPay(bucket, o.num, o.w) : bucket;
  return { p: p + x, b, l, c: a - bpsShare(a, pb) - bpsShare(a, bb) - bpsShare(a, lb), heldNew, bucket };
}
const u64At = (b: Buffer, o: number) => b.readBigUInt64LE(o);
const putU64 = (b: Buffer, o: number, v: bigint) => b.writeBigUInt64LE(v, o);
const tokAmount = (b: Buffer) => b.readBigUInt64LE(64);
const ekind = (err: any): string => err === null || err === undefined ? "ok" : typeof err === "string" ? err
  : err.InstructionError ? (typeof err.InstructionError[1] === "string" ? err.InstructionError[1] : typeof err.InstructionError[1]?.Custom === "number" ? `custom ${err.InstructionError[1].Custom}` : JSON.stringify(err.InstructionError[1])) : JSON.stringify(err);

async function main() {
  console.log(`launcher guards GC: RPC ${RPC} core ${P.toBase58()} launcher ${LP.toBase58()}`);
  const protocolOwner = Keypair.generate(), creator = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate(), lpOwner = Keypair.generate(), stranger = Keypair.generate();
  const PROTOCOL_BPS = 2000n, BUFFER_BPS = 1200n, LP_BPS = 3200n, LP_LOCKUP = 150n, LP_DRIP = 1200n;
  const MOCK_PUSH = PYTH_PUSH_PROGRAM;
  const ZPK = (n: number) => PublicKey.findProgramAddressSync([Buffer.from("gc-fake"), Buffer.from([n])], LP)[0];

  // ---------------- state prefix: cfg (InitLauncher), one launched market, real trade fees
  const mkCfg = async () => { const c = await newProgAcct(LP, LAUNCHER_CFG_SIZE_V7), g = await newProgAcct(LP, FEED_REGISTRY_SIZE); return { kp: c.kp, reg: g.kp, ix: [c.ix, g.ix] }; };
  const cfg = await mkCfg();
  await send([...cfg.ix, initLauncher(LP, {
    cfg: cfg.kp.publicKey, registry: cfg.reg.publicKey, pythPushProg: MOCK_PUSH, percolator: P, dex: DEX, protocolOwner: protocolOwner.publicKey, insuranceModule: IM, oracleAdapter: OA, percolatorVault: PVP,
    protocolBps: PROTOCOL_BPS, bufferBps: BUFFER_BPS, lpBps: LP_BPS, minTradeFeeBps: 5n, bufCooldown: BUF_COOLDOWN, bufDelay: BUF_DELAY,
    feedOwners: [Keypair.generate().publicKey, Keypair.generate().publicKey, Keypair.generate().publicKey], authority: funder.publicKey, minLpLockup: LP_LOCKUP, lpDripSlots: LP_DRIP })], [cfg.kp, cfg.reg]);
  const CFG = cfg.kp.publicKey, cfgData0 = await acct(CFG);
  const c0 = parseLauncherCfg(cfgData0);
  check("GC.init", c0.lpDripSlots === LP_DRIP && c0.minLpLockup === LP_LOCKUP && c0.vaultProg?.equals?.(PVP) !== false, `cfg ${CFG.toBase58().slice(0, 8)}… w ${c0.lpDripSlots} cap ${c0.minLpLockup}`);
  const params: LaunchParams = { initPrice: 100_000_000n, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: 1500n, minMm: 1000n };
  const rec = await newProgAcct(LP, MARKET_RECORD_SIZE), mkt = await newProgAcct(P, MARKET_SIZE), adp = Keypair.generate();
  const [split, sbump] = deriveSplitPda(LP, rec.kp.publicKey);
  const [bufPool, bufBump] = deriveInsPool(IM, mkt.kp.publicKey, BUF_COOLDOWN, BUF_DELAY, 1);
  const [adpAuth, oracleBump] = deriveOracleAuth(OA, adp.publicKey);
  await send([rec.ix, mkt.ix, launchMarket(LP, { cfg: CFG, record: rec.kp.publicKey, creator: creator.publicKey, percolator: P, dex: DEX, market: mkt.kp.publicKey, mint: MINT,
    oracleAuth: adpAuth, splitPda: split, bump: sbump, bufBump, params: { ...params, bufferAuth: bufPool }, oracleCfg: adp.publicKey, oracleBump, oracleClass: 0 })], [rec.kp, mkt.kp, creator]);
  const REC0 = rec.kp.publicKey, MKT0 = mkt.kp.publicKey;
  const recData0 = await acct(REC0), mktData0 = await acct(MKT0);
  const tokFor = async (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
  const aliceTok = await tokFor(alice.publicKey), bobTok = await tokFor(bob.publicKey);
  for (const t of [aliceTok, bobTok]) await mintTo(conn, funder, MINT, t, funder, 1_000_000_000n, [], { commitment: "confirmed" });
  const pA = await newProgAcct(P, PORTFOLIO_SIZE), pB = await newProgAcct(P, PORTFOLIO_SIZE), pL = await newProgAcct(P, PORTFOLIO_SIZE);
  await send([pA.ix, initPortfolio(P, { dex: DEX, portfolio: pA.kp.publicKey, owner: alice.publicKey }), pB.ix, initPortfolio(P, { dex: DEX, portfolio: pB.kp.publicKey, owner: bob.publicKey }),
    pL.ix, initPortfolio(P, { dex: DEX, portfolio: pL.kp.publicKey, owner: lpOwner.publicKey })], [pA.kp, alice, pB.kp, bob, pL.kp, lpOwner]);
  await send([depositCollateral(P, V, { portfolio: pA.kp.publicKey, depositor: alice.publicKey, sourceToken: aliceTok, amount: 500_000_000n }),
    depositCollateral(P, V, { portfolio: pB.kp.publicKey, depositor: bob.publicKey, sourceToken: bobTok, amount: 500_000_000n })], [alice, bob]);
  await send([trade(P, { dex: DEX, market: MKT0, longPortfolio: pA.kp.publicKey, longOwner: alice.publicKey, shortPortfolio: pB.kp.publicKey, shortOwner: bob.publicKey, mode: TRADE_MODE.OPEN, qty: 10_000_000n })], [alice, bob]);
  const m0 = parseMarket(await acct(MKT0));
  check("GC.fees-accrued", m0.rewardAccrued >= 1_000_000n, `real market ${MKT0.toBase58().slice(0, 8)}… rewardAccrued ${m0.rewardAccrued} (the dex F bucket and the SPL vault hold it)`);
  const PFL_L = pL.kp.publicKey, PFL_A = pA.kp.publicKey, bufBase = m0.buffer;
  const capOf = async (k: PublicKey) => parsePortfolio(await acct(k)).capital;

  // ---------------- scenario factory
  /** a raw SPL token account (165 B) */
  const rawTok = async (o: { owner: PublicKey; mint?: PublicKey; state?: number; len?: number; progOwner?: PublicKey }) => {
    const k = Keypair.generate().publicKey, d = Buffer.alloc(o.len ?? 165);
    (o.mint ?? MINT).toBuffer().copy(d, 0); o.owner.toBuffer().copy(d, 32); if (d.length > 108) d[108] = o.state ?? 1;
    await setRawAccount(k, o.progOwner ?? TOKEN_PROGRAM_ID, d, 2_039_280); return k;
  };
  const rawVault = async (o: { shares?: bigint; owner?: PublicKey; extra?: number; magic?: number; port?: PublicKey } = {}) => {
    const k = Keypair.generate().publicKey, d = Buffer.alloc(PV.size + (o.extra ?? 0));
    d.writeUInt32LE(o.magic ?? PV.magic, 0); (o.port ?? PFL_L).toBuffer().copy(d, PV.vaultPortfolio); putU64(d, PV.totalShares, o.shares ?? 5_000_000n);
    await setRawAccount(k, o.owner ?? PVP, d); return k;
  };
  type SO = { held?: bigint; a?: bigint; last?: bigint; bps?: [bigint, bigint, bigint]; bound?: boolean; status?: number; marketIdAdd?: bigint; rewardRecipient?: PublicKey; cfgMod?: (b: Buffer) => void;
    vault?: Parameters<typeof rawVault>[0]; protoTok?: Parameters<typeof rawTok>[0]; boundTo?: PublicKey };
  const curSlot = async () => BigInt(await conn.getSlot("confirmed"));
  const scn = async (o: SO = {}) => {
    const R = Keypair.generate().publicKey, M = Keypair.generate().publicKey; let C = CFG;
    const [sp, bump] = deriveSplitPda(LP, R);
    if (o.cfgMod) { const cd = Buffer.from(cfgData0); o.cfgMod(cd); C = Keypair.generate().publicKey; await setRawAccount(C, LP, cd, (await conn.getAccountInfo(CFG))!.lamports); }
    const held = o.held ?? 400_000n, a = o.a ?? 1_000_003n, [pb, bb, lb] = o.bps ?? [PROTOCOL_BPS, BUFFER_BPS, LP_BPS], bound = o.bound ?? true;
    const last = o.last ?? 1n;
    const rd = Buffer.from(recData0); C.toBuffer().copy(rd, RC.cfg); M.toBuffer().copy(rd, RC.market); rd[RC.splitBump] = bump;
    putU64(rd, RC.protocolBps, pb); putU64(rd, RC.bufferBps, bb); putU64(rd, RC.lpBps, lb); putU64(rd, RC.heldLp, held); putU64(rd, RC.lastLpSlot, last);
    putU64(rd, RC.marketId, u64At(rd, RC.marketId) + (o.marketIdAdd ?? 0n));
    const vault = bound ? await rawVault(o.vault) : ZPK(1);
    if (bound) (o.boundTo ?? PFL_L).toBuffer().copy(rd, RC.lpPortfolio);
    await setRawAccount(R, LP, rd, (await conn.getAccountInfo(REC0))!.lamports);
    const md = Buffer.from(mktData0); putU64(md, MK.rewardAccrued, held + a); (o.rewardRecipient ?? sp).toBuffer().copy(md, MK.rewardRecipient); if (o.status !== undefined) md[MK.status] = o.status;
    await setRawAccount(M, P, md, (await conn.getAccountInfo(MKT0))!.lamports);
    const protoTok = await rawTok(o.protoTok ?? { owner: protocolOwner.publicKey }), creatorTok = await rawTok({ owner: creator.publicKey }), bufTok = await rawTok({ owner: sp });
    return { R, M, C, sp, bump, held, a, pb, bb, lb, bound, last, vault, lpPfl: bound ? (o.boundTo ?? PFL_L) : ZPK(2), protoTok, creatorTok, bufTok, mktData: md };
  };
  type Sc = Awaited<ReturnType<typeof scn>>;
  type Ov = Partial<{ cfg: PublicKey; percProg: PublicKey; dex: PublicKey; mint: PublicKey; mkt: PublicKey; splitPda: PublicKey; protoTok: PublicKey; lpPfl: PublicKey; lpVault: PublicKey; mrecRo: boolean }>;
  const run = async (s: Sc, ov: Ov = {}) => {
    const k = { cfg: ov.cfg ?? s.C, rec: s.R, perc: ov.percProg ?? P, dex: ov.dex ?? DEX, mkt: ov.mkt ?? s.M, split: ov.splitPda ?? s.sp, mint: ov.mint ?? MINT, vault: VAULT,
      proto: ov.protoTok ?? s.protoTok, cre: s.creatorTok, tp: TOKEN_PROGRAM_ID, buf: s.bufTok, lpPfl: ov.lpPfl ?? s.lpPfl, lpVault: ov.lpVault ?? s.vault };
    const ix0 = distribute(LP, { cfg: k.cfg, record: k.rec, percolator: k.perc, dex: k.dex, market: k.mkt, splitPda: k.split, mint: k.mint, dexVault: k.vault, protocolTok: k.proto, creatorTok: k.cre,
      tokenProgram: k.tp, bufTok: k.buf, lpPortfolio: k.lpPfl, lpVault: k.lpVault });
    if (ov.mrecRo) ix0.keys[1] = { ...ix0.keys[1], isWritable: false };
    const inc = [k.rec, k.mkt, k.proto, k.cre, k.buf, k.lpPfl];
    const sim = await conn.simulateTransaction(new Transaction().add(ix0), [funder], inc);
    const err = sim.value.err; const accs = sim.value.accounts ?? [];
    const dat = (i: number) => (accs[i]?.data ? Buffer.from(accs[i]!.data[0], "base64") : undefined);
    const out: any = { kind: ekind(err), logs: (sim.value.logs ?? []).slice(-4).join(" | ").slice(0, 300) };
    if (err === null && dat(0)) { out.rec = parseMarketRecord(dat(0)!); out.mkt = parseMarket(dat(1)!); out.proto = tokAmount(dat(2)!); out.cre = tokAmount(dat(3)!); out.buf = tokAmount(dat(4)!);
      const pd = dat(5); out.pfl = pd && pd.length === PORTFOLIO_SIZE ? parsePortfolio(pd).capital : undefined; }
    return out;
  };
  const want = (id: string, r: any, w: number | string, why: string) => {
    const ws = typeof w === "number" ? `custom ${w}` : w;
    check(id, r.kind === ws, `${why}: ${r.kind === "ok" ? "WOULD LAND (simulated)" : "refused " + r.kind} (want ${ws}; ${r.logs})`);
  };
  /** the normal-path assertion: every payee's exact amount for plan `e`; `lastMoves` = the LP clock must have been restarted */
  const exact = async (idp: string, s: Sc, r: any, e: ReturnType<typeof plan>, why: string, o: { lastMoves?: boolean; cum?: boolean } = {}) => {
    if (r.kind !== "ok") { for (const n of ["proto", "buffer", "lp", "creator", "state"]) check(`${idp}.${n}`, false, `${why}: Distribute refused ${r.kind} ${r.logs}`); return; }
    const pflBefore = s.bound ? await capOf(s.lpPfl) : 0n;
    check(`${idp}.proto`, r.proto === e.p && r.rec.cumProtocol === e.p, `${why}: protocol token +${r.proto} (want ${e.p}), cumProtocol ${r.rec.cumProtocol}`);
    check(`${idp}.buffer`, r.mkt.buffer - bufBase === e.b && r.rec.cumBuffer === e.b && r.buf === 0n, `${why}: Market.buffer +${r.mkt.buffer - bufBase} (want ${e.b}), cumBuffer ${r.rec.cumBuffer}, transit left ${r.buf}`);
    check(`${idp}.lp`, r.rec.cumLp === e.l && (!s.bound || (r.pfl !== undefined && r.pfl - pflBefore === e.l)), `${why}: cumLp ${r.rec.cumLp} (want ${e.l}), LP portfolio capital +${r.pfl !== undefined ? r.pfl - pflBefore : "n/a"}`);
    check(`${idp}.creator`, r.cre === e.c && r.rec.cumCreator === e.c, `${why}: creator token +${r.cre} (want ${e.c})`);
    const lastOk = o.lastMoves === undefined ? true : o.lastMoves ? r.rec.lastLpSlot > s.last : r.rec.lastLpSlot === s.last;
    check(`${idp}.state`, r.rec.heldLp === e.heldNew && r.mkt.rewardAccrued === e.heldNew && lastOk && r.rec.distributions === 1n,
      `${why}: heldLp ${r.rec.heldLp} == rewardAccrued ${r.mkt.rewardAccrued} (want ${e.heldNew}); lastLpSlot ${s.last} -> ${r.rec.lastLpSlot} (${o.lastMoves === undefined ? "free" : o.lastMoves ? "must move" : "must stay"})`);
  };
  const numOf = (now: bigint, last: bigint, w: bigint, cap: bigint) => { const dt = now > last ? now - last : 0n, dtw = dt < w ? dt : w; return dtw < cap ? dtw : cap; };

  // ================= normal split, bound live vault (kills the IF of the four payment branches, 2120 IF, 2128 IF, 2157 IF, 1752 IF)
  { const s = await scn(); const r = await run(s);
    const now = r.kind === "ok" ? r.rec.lastLpSlot : 0n, num = numOf(now, s.last, LP_DRIP, LP_LOCKUP);
    const e = plan(s.a, s.held, s.pb, s.bb, s.lb, { bufOk: true, vs: 2, num, w: LP_DRIP });
    check("GC.dist.live-drip-capped", r.kind === "ok" && num === LP_CAP(LP_LOCKUP), `bound live vault, last ${s.last} now ${now}: drip numerator ${num} (want cap ${LP_LOCKUP})`);
    await exact("GC.dist.live", s, r, e, `Active, bound, live vault; a ${s.a} held ${s.held}`, { lastMoves: true }); }
  function LP_CAP(x: bigint) { return x; }

  // ================= drip numerator: dt below the cap, between cap and w, and above w (2129 / 2130)
  for (const [name, back] of [["dt-small", 10n], ["dt-mid", 1000n]] as [string, bigint][]) {
    const cs = await curSlot(); const s = await scn({ last: cs - back }); const r = await run(s);
    const now = r.kind === "ok" ? r.rec.lastLpSlot : 0n, num = numOf(now, s.last, LP_DRIP, LP_LOCKUP);
    const e = plan(s.a, s.held, s.pb, s.bb, s.lb, { bufOk: true, vs: 2, num, w: LP_DRIP });
    check(`GC.dist.${name}.numerator`, r.kind === "ok" && (back === 10n ? num < LP_LOCKUP : num === LP_LOCKUP), `now - last = ${now - s.last}: numerator ${num} (cap ${LP_LOCKUP}, w ${LP_DRIP})`);
    await exact(`GC.dist.${name}`, s, r, e, `dt ${now - s.last}`, { lastMoves: true }); }
  // defence in depth (not reachable through InitLauncher, which forces w >= 8 x cap): a cfg whose w is below the lockup cap; dt > w must use dtw = w
  { const s = await scn({ cfgMod: (b) => putU64(b, CF.lpDripSlots, 100n) }); const r = await run(s);
    const now = r.kind === "ok" ? r.rec.lastLpSlot : 0n, num = numOf(now, s.last, 100n, LP_LOCKUP);
    const e = plan(s.a, s.held, s.pb, s.bb, s.lb, { bufOk: true, vs: 2, num, w: 100n });
    check("GC.dist.w-below-cap.numerator", r.kind === "ok" && num === 100n, `cfg w 100 < cap ${LP_LOCKUP}, dt ${now - s.last} > w: numerator ${num} (want w = 100)`);
    await exact("GC.dist.w-below-cap", s, r, e, "w 100 below the lockup cap, dt above w", { lastMoves: true }); }
  // last LP slot in the future: dt = 0 (2128 IT), nothing paid to the vault, bucket held, clock unchanged
  { const cs = await curSlot(); const s = await scn({ last: cs + 1_000_000n }); const r = await run(s);
    const e = plan(s.a, s.held, s.pb, s.bb, s.lb, { bufOk: true, vs: 2, num: 0n, w: LP_DRIP });
    await exact("GC.dist.future-last", s, r, e, "lastLpSlot in the future: dt 0, LP leg held", { lastMoves: false }); }

  // ================= vaultState result (1752): live-share threshold DEAD + MIN_LIVE = 101000
  { const s = await scn({ vault: { shares: DEAD_PV_SHARES + LP_MIN_LIVE_SHARES - 1n } }); const r = await run(s);
    const e = plan(s.a, s.held, s.pb, s.bb, s.lb, { bufOk: true, vs: 1, num: 0n, w: LP_DRIP });
    await exact("GC.dist.vault-below-live", s, r, e, "vault totalShares 100999 (dead only plus dust): LP leg held, nothing donated", { lastMoves: true }); }
  { const s = await scn({ vault: { shares: DEAD_PV_SHARES + LP_MIN_LIVE_SHARES } }); const r = await run(s);
    const now = r.kind === "ok" ? r.rec.lastLpSlot : 0n;
    const e = plan(s.a, s.held, s.pb, s.bb, s.lb, { bufOk: true, vs: 2, num: numOf(now, s.last, LP_DRIP, LP_LOCKUP), w: LP_DRIP });
    await exact("GC.dist.vault-at-live", s, r, e, "vault totalShares 101000 (exactly live): LP leg dripped", { lastMoves: true }); }

  // ================= unbound record (2120 IT, 2148 IT, 2157 IT): LP leg held in Core, the creator gets only its share, the drip clock untouched
  { const s = await scn({ bound: false, last: 777n }); const r = await run(s);
    const e = plan(s.a, s.held, s.pb, s.bb, s.lb, { bufOk: true, vs: 0, num: 0n, w: LP_DRIP });
    await exact("GC.dist.unbound", s, r, e, "no vault bound (lpPortfolio zero, distinct placeholder accounts)", { lastMoves: false }); }
  // dust: a = 2 -> protocol, buffer and LP shares floor to 0 (2140 IT, 2143 IT, 2148 IT: Core reads amount 0 as "all")
  { const s = await scn({ bound: false, held: 0n, a: 2n, last: 777n }); const r = await run(s);
    const e = plan(2n, 0n, s.pb, s.bb, s.lb, { bufOk: true, vs: 0, num: 0n, w: LP_DRIP });
    await exact("GC.dist.dust", s, r, e, "a = 2: only the creator share is non-zero", { lastMoves: false }); }
  // creator share 0 (2153 IT): bps 3000 / 3000 / 4000 sum to 100% and a = 10000
  { const s = await scn({ bound: false, held: 0n, a: 10_000n, bps: [3000n, 3000n, 4000n], last: 777n }); const r = await run(s);
    const e = plan(10_000n, 0n, 3000n, 3000n, 4000n, { bufOk: true, vs: 0, num: 0n, w: LP_DRIP });
    check("GC.dist.creator-zero.plan", e.c === 0n && e.p === 3000n && e.b === 3000n && e.heldNew === 4000n, `plan: creator ${e.c}, protocol ${e.p}, buffer ${e.b}, held ${e.heldNew}`);
    await exact("GC.dist.creator-zero", s, r, e, "bps sum 10000, a 10000: the creator share is 0 and no creator claim may be sent", { lastMoves: false }); }
  // terminal market (status Resolved), vault bound but dead: protocol takes the buffer leg and the whole LP bucket (planProtocol / planLpProto)
  { const s = await scn({ status: 2, vault: { shares: 5_000n } }); const r = await run(s);
    const e = plan(s.a, s.held, s.pb, s.bb, s.lb, { bufOk: false, vs: 1, num: 0n, w: LP_DRIP });
    await exact("GC.dist.resolved-dead-vault", s, r, e, "Resolved market, dead vault: buffer leg and LP bucket go to the protocol", { lastMoves: true }); }

  // ================= Distribute guards (each one violated alone; every earlier guard passes)
  { const s = await scn(); want("GC.dist.mrec-readonly", await run(s, { mrecRo: true }), "InvalidAccountData", "record passed read-only"); }
  { const s = await scn(); want("GC.dist.perc-prog", await run(s, { percProg: IM }), LERR.progMismatch, "Core program account is not cfg.percProg"); }
  { const s = await scn(); want("GC.dist.dex", await run(s, { dex: PFL_A }), LERR.dexMismatch, "dex account is not cfg.dex"); }
  { const s = await scn(); want("GC.dist.mint", await run(s, { mint: IM }), LERR.mintMismatch, "mint account is not cfg.quoteMint"); }
  { const s = await scn(); const m3 = Keypair.generate().publicKey; await setRawAccount(m3, P, s.mktData, (await conn.getAccountInfo(MKT0))!.lamports);
    want("GC.dist.mkt-key", await run(s, { mkt: m3 }), LERR.mktMismatch, "a byte-identical copy of the Core market under another key (same marketId, same rewardRecipient)"); }
  { const s = await scn({ marketIdAdd: 1n }); want("GC.dist.mkt-id", await run(s), LERR.mktMismatch, "record marketId differs from the Core market's marketId (the key matches)"); }
  { const other = Keypair.generate().publicKey; const s = await scn({ rewardRecipient: other }); want("GC.dist.reward-recipient", await run(s), LERR.badSplitPda, "market.rewardRecipient is not the split PDA passed"); }
  { const s = await scn({ bps: [10_001n, 0n, 0n], bound: false }); want("GC.dist.bps-protocol-over", await run(s), LERR.badParams, "record protocolBps 10001 > 10000"); }
  { const s = await scn({ bps: [0n, 10_001n, 0n], bound: false }); want("GC.dist.bps-buffer-over", await run(s), LERR.badParams, "record bufferBps 10001 > 10000"); }
  { const s = await scn({ bps: [0n, 0n, 10_001n], bound: false }); want("GC.dist.bps-lp-over", await run(s), LERR.badParams, "record lpBps 10001 > 10000"); }
  { const s = await scn({ bps: [5000n, 4000n, 2000n], bound: false }); want("GC.dist.bps-sum-over", await run(s), LERR.badParams, "record bps 5000 + 4000 + 2000 > 10000"); }
  { const s = await scn({ cfgMod: (b) => putU64(b, CF.lpDripSlots, 0n) }); want("GC.dist.drip-zero", await run(s), LERR.badParams, "cfg.lpDripSlots 0"); }
  { const s = await scn({ cfgMod: (b) => putU64(b, CF.lpDripSlots, 216_001n) }); want("GC.dist.drip-over-max", await run(s), LERR.badParams, "cfg.lpDripSlots 216001 > LP_DRIP_MAX 216000"); }
  { const s = await scn({ bound: false, a: 0n, last: 777n }); want("GC.dist.nothing-accrued", await run(s), LERR.nothingAccrued, "a = 0, nothing to drip, no vault"); }
  { const s = await scn({ a: 5n }); want("GC.dist.lp-portfolio-wrong", await run(s, { lpPfl: PFL_A }), LERR.badVault, "LP share to a portfolio other than record.lpPortfolio (the vault still names the bound one)"); }

  // ================= vaultState guards (record bound to PFL_L; the account under test is the only wrong one)
  { const s = await scn({ vault: { owner: stranger.publicKey } }); want("GC.vault.owner", await run(s), LERR.badVault, "vault account not owned by cfg.vaultProg"); }
  { const s = await scn({ vault: { extra: 8 } }); want("GC.vault.size", await run(s), LERR.badVault, "vault account 312 B instead of 304 B"); }
  { const s = await scn({ vault: { magic: 0x544c5651 } }); want("GC.vault.magic", await run(s), LERR.badVault, "vault account with a wrong magic"); }
  { const s = await scn({ vault: { port: PFL_A } }); want("GC.vault.portfolio", await run(s), LERR.badVault, "vault.vaultPortfolio is not record.lpPortfolio"); }
  { const s = await scn(); const k = await rawVault({ port: PFL_A }); want("GC.vault.not-bound-vault", await run(s, { lpVault: k }), LERR.badVault, "another vault (its portfolio is not the bound one)"); }

  // ================= checkDestTok guards (protocol slot; the other four properties are right)
  { const s = await scn({ protoTok: { owner: protocolOwner.publicKey, progOwner: SystemProgram.programId } }); want("GC.dest.owner-program", await run(s), LERR.badDestination, "destination not owned by the token program"); }
  { const s = await scn({ protoTok: { owner: protocolOwner.publicKey, len: 164 } }); want("GC.dest.short", await run(s), LERR.badDestination, "destination data 164 B < 165"); }
  { const s = await scn({ protoTok: { owner: protocolOwner.publicKey, mint: DEX } }); want("GC.dest.mint", await run(s), LERR.badDestination, "destination token account of another mint"); }
  { const s = await scn({ protoTok: { owner: stranger.publicKey } }); want("GC.dest.owner", await run(s), LERR.badDestination, "destination owned by a stranger (not protocolOwner)"); }
  { const s = await scn({ protoTok: { owner: protocolOwner.publicKey, state: 0 } }); want("GC.dest.uninitialized", await run(s), LERR.badDestination, "destination token account state 0 (uninitialized)"); }
  { const s = await scn({ protoTok: { owner: protocolOwner.publicKey, state: 2 } }); want("GC.dest.frozen", await run(s), LERR.badDestination, "destination token account state 2 (frozen)"); }

  // ================= a Core CPI that fails must fail the Distribute (the `rc == 0` checks after the three CPIs; see ci/launcher-mutants-equivalent.tsv)
  const notOk = (id: string, r: any, why: string) => check(id, r.kind !== "ok", `${why}: ${r.kind === "ok" ? "WOULD LAND (simulated)" : "refused " + r.kind} (${r.logs})`);
  { const s = await scn({ bound: false, held: 0n, a: 1_000_000_000_000_000n }); notOk("GC.cpi.claim-fails", await run(s), "market.rewardAccrued 1e15 far above the dex F bucket: the first ClaimReward fails in Core"); }
  { const s = await scn({ bound: false }); const md = Buffer.from(s.mktData); putU64(md, 400, 0xffff_ffff_ffff_f000n); await setRawAccount(s.M, P, md, (await conn.getAccountInfo(MKT0))!.lamports);
    notOk("GC.cpi.deposit-buffer-fails", await run(s), "Market.buffer at u64 max - 4096: Core DepositBuffer overflows"); }
  { const cp = Keypair.generate().publicKey, pd = Buffer.from(await acct(PFL_L)); putU64(pd, 88, 0xffff_ffff_ffff_f000n); await setRawAccount(cp, P, pd, (await conn.getAccountInfo(PFL_L))!.lamports);
    const s = await scn({ boundTo: cp, vault: { port: cp } }); notOk("GC.cpi.deposit-collateral-fails", await run(s), "LP portfolio capital at u64 max - 4096: Core DepositCollateral overflows"); }

  const failed = rows.filter((x) => !x.ok).length;
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ rows, passed: rows.length - failed, failed }, null, 1));
  console.log(`\nLAUNCHER GC E2E: ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, e?.stack ?? "", (e?.logs ?? []).join("\n")); console.log(`\nLAUNCHER GC E2E: ${rows.filter((x) => x.ok).length} ok / ${rows.filter((x) => !x.ok).length + 1} failed (fatal)`); process.exit(1); });
