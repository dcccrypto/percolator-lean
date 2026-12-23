/**
 * BufferTranche FINDINGS-11 e2e (add-on checklist item 4, lane addon-mutants): VALUE / BOUNDARY / STATE-WRITE rows for the mutants of
 * ci/btranche-mutants.tsv that survive main and f10 (window comparisons, `> 0` vs `>= 0`, price guard, Init bounds, dropped stores, removed
 * value guards). ONE simnet session; every row SIMULATES (nothing it does lands), so rows do not depend on each other.
 *   Y1  InitTranche on the launched market (fresh cfg / IM receipt / staging per row): parameter bounds at equality, lastSync stamp,
 *       a 208 B record, a two-leg oracle cfg with 19 accounts, and forged pins (owner / length / magic / pinned ids)
 *   Y2  a second tranche W2 (exitDelay 100000, exitWindow 25000, minDeposit 1) before its first senior: notice / release guards while
 *       now <= exitDelay + exitWindow, the re-seed credit at exactly DEAD_SHARES
 *   Y3  the main tranche at a paused slot: write-only stamps (lastSync, jReqSlot), RequestExit / CancelExit / CompleteExit guards, the
 *       closed-receipt magic (same-transaction revival), minShares / minJunior at equality
 *   Y4  W2 at chosen books (cfg ledger fields, Market.buffer / status / oiLong written with surfnet_setAccount, restored after each row):
 *       the settle wrap guard, the price guard at both boundaries, birth / wiped-out / mint-zero guards, IM credit 0 and dust exits,
 *       burning every IM share, the OPEN-gate dead-share bound, the FINAL fold stores, JuniorWithdraw over jv and its jv store
 *   Y5  the main tranche with the clock paused and moved to exact slots: ticket at unlock / unlock+window, notice at jUnlock / jUnlock+D+W /
 *       +1, the release window for deposits at the same three slots
 * Rows marked [forged] need an account state no instruction of this program can produce (the program-owned pins, a cfg's parameters, a
 * receipt's share count); they are kept separate in the kill table. Rows marked [books] set ledger or Market fields to values that real
 * activity can reach (fees or losses on the buffer, gains to the senior class) without the activity; the books stay consistent with the
 * live NAV unless the row says otherwise.
 * Env: as btranche-findings10-e2e.ts (BT_ABI=7, run by e2e-btranche.sh); F11_ONLY (comma list of families, e.g. Y3,Y5: debugging only).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, VersionedTransaction, sendAndConfirmTransaction } from "@solana/web3.js";
import { createAccount as createTokAccount, mintTo } from "@solana/spl-token";
import { deriveDexVault, deriveOracleAuth, adapterInit } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool, MODULE_INS_RECEIPT_SIZE, InsPoolOff, InsRecOff } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { MARKET_SIZE, ADAPTER_CFG_SIZE, MktOff } from "../../work/percolator-cli-local/src/lean/constants.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { MARKET_RECORD_SIZE, deriveSplitPda, launchMarket, LaunchParams } from "../client/launcher.js";
import { pushFeedOf, initLauncherV7, activateV7, V7_MAX_STALENESS, V7_MAX_FEED_AGE, V7_MAX_CONF_BPS } from "./btranche-world.js";
import {
  BERR, deriveTranchePda, derivePinsPda, initTranche, trancheVerifyAccounts, depositSenior, depositJunior, sync,
  requestExit, cancelExit, completeExit, completeExitUnsafe, juniorWithdraw, juniorWithdrawUnsafe, juniorNotice, closeReceipt, initPins, type TrEnv, type TrParams,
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
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
const PERR = { invalidMagic: 100 } as const;
const C = (n: number) => `Custom:${n}`;
const NOWHERE = Keypair.generate().publicKey;
const U64_MAX = (1n << 64n) - 1n;

type Row = { id: string; ok: boolean; detail: string }; const rows: Row[] = [];
const check = (id: string, ok: boolean, detail: string) => { rows.push({ id, ok, detail }); console.log(`${ok ? "ok  " : "FAIL"} ${id}: ${detail}`); };
const info = async (k: PublicKey) => (await conn.getAccountInfo(k, "confirmed"))!;
const acct = async (k: PublicKey) => Buffer.from((await info(k)).data);
const sendRaw = (ixs: TransactionInstruction[], s: Keypair[]) => sendAndConfirmTransaction(conn, new Transaction().add(...ixs), [funder, ...s.filter((k) => !k.publicKey.equals(funder.publicKey))], { commitment: "confirmed" });
const rentFor = (n: number) => conn.getMinimumBalanceForRentExemption(n);
async function newProgAcct(owner: PublicKey, size: number) {
  const kp = Keypair.generate();
  return { kp, ix: SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: kp.publicKey, lamports: await rentFor(size), space: size, programId: owner }) };
}
const tokFor = (owner: PublicKey) => createTokAccount(conn, funder, MINT, owner, Keypair.generate(), { commitment: "confirmed" });
async function rpc(method: string, params: any[]) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
  const j: any = await r.json(); if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`); return j.result;
}
const setAcct = (key: PublicKey, owner: PublicKey, data: Buffer, lamports = 50_000_000) =>
  rpc("surfnet_setAccount", [key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }]);
async function forge(owner: PublicKey, data: Buffer, kp?: Keypair) { const k = kp ?? Keypair.generate(); await setAcct(k.publicKey, owner, data); return k.publicKey; }
const withKey = (b: Buffer, off: number, k: PublicKey) => { const c = Buffer.from(b); k.toBuffer().copy(c, off); return c; };
const withU64 = (b: Buffer, off: number, v: bigint) => { const c = Buffer.from(b); c.writeBigUInt64LE(v, off); return c; };
const withU8 = (b: Buffer, off: number, v: number) => { const c = Buffer.from(b); c[off] = v; return c; };
const rnd = () => Keypair.generate().publicKey;
const tokBytes = (mint: PublicKey, owner: PublicKey, amount = 0n) => { const b = Buffer.alloc(165); mint.toBuffer().copy(b, 0); owner.toBuffer().copy(b, 32); b.writeBigUInt64LE(amount, 64); b[108] = 1; return b; };
const cloneIx = (ix: TransactionInstruction) => new TransactionInstruction({ programId: ix.programId, data: Buffer.from(ix.data), keys: ix.keys.map((k) => ({ ...k })) });
const setKey = (ix: TransactionInstruction, i: number, pubkey: PublicKey) => { const c = cloneIx(ix); c.keys[i] = { ...c.keys[i], pubkey }; return c; };

/** temporarily rewrite accounts (owner kept unless given), run `fn`, put the exact bytes / owner / lamports back */
type Patch = { key: PublicKey; f: (b: Buffer) => Buffer; owner?: PublicKey };
async function withPatch(ps: Patch[], fn: () => Promise<void>) {
  const saved: { key: PublicKey; owner: PublicKey; data: Buffer; lamports: number }[] = [];
  try {
    for (const p of ps) { const a = await info(p.key); const s = { key: p.key, owner: a.owner, data: Buffer.from(a.data), lamports: a.lamports }; saved.push(s);
      await setAcct(p.key, p.owner ?? s.owner, p.f(Buffer.from(s.data)), s.lamports); }
    await fn();
  } finally { for (const s of saved.reverse()) await setAcct(s.key, s.owner, s.data, s.lamports); }
}

// ------------------------------------------------------------------ simulation
type Sim = { err: string | null; accts: (Buffer | null)[] };
/** simulate `ixs` as one transaction; err null = it would land; `read`: accounts whose post-simulation bytes are returned */
async function simX(ixs: TransactionInstruction[], signers: Keypair[], read: PublicKey[] = []): Promise<Sim> {
  const tx = new Transaction().add(...ixs); tx.feePayer = funder.publicKey; tx.recentBlockhash = (await conn.getLatestBlockhash("confirmed")).blockhash;
  const msg = tx.compileMessage(); const need = msg.accountKeys.slice(0, msg.header.numRequiredSignatures);
  const ks = [funder, ...signers].filter((k, i, a) => need.some((n) => n.equals(k.publicKey)) && a.findIndex((x) => x.publicKey.equals(k.publicKey)) === i);
  const vtx = new VersionedTransaction(msg); vtx.sign(ks);
  const r = await conn.simulateTransaction(vtx, { sigVerify: true, commitment: "confirmed", ...(read.length ? { accounts: { encoding: "base64" as const, addresses: read.map((k) => k.toBase58()) } } : {}) });
  const accts = (r.value.accounts ?? []).map((a: any) => (a ? Buffer.from(a.data[0], "base64") : null));
  const e: any = r.value.err; if (!e) return { err: null, accts };
  const ie = e.InstructionError; if (ie) { const x = ie[1]; return { err: typeof x === "string" ? x : x?.Custom !== undefined ? C(x.Custom) : JSON.stringify(x), accts }; }
  return { err: JSON.stringify(e), accts };
}
const ONLY = (process.env.F11_ONLY ?? "").split(",").filter(Boolean);
const fam = (id: string) => id.split(".")[0];
const show = (x: string | null) => (x === null ? "LANDS" : x);
const asList = (x: TransactionInstruction | TransactionInstruction[]) => (Array.isArray(x) ? x : [x]);
/** a refusal / landing row: want exactly `want` (null = lands). `mut`: the manifest ids the row is aimed at (documentation only). */
async function row(id: string, mut: string, what: string, ix: TransactionInstruction | TransactionInstruction[], signers: Keypair[], want: string | null) {
  if (ONLY.length && !ONLY.includes(fam(id))) return;
  let got: string | null; try { got = (await simX(asList(ix), signers)).err; } catch (e: any) { got = `THROW ${`${e?.message ?? e}`.slice(0, 160)}`; }
  check(id, got === want, `${what}${mut ? ` {${mut}}` : ""}: ${show(got)} (want ${show(want)})`);
}
/** a state row: the simulation must land, then every named check on the post-simulation bytes of `read` must hold (one printed row each) */
type SCheck = [name: string, mut: string, f: (a: Buffer[]) => [boolean, string]];
async function srow(id: string, what: string, ix: TransactionInstruction | TransactionInstruction[], signers: Keypair[], read: PublicKey[], checks: SCheck[]) {
  if (ONLY.length && !ONLY.includes(fam(id))) return;
  let s: Sim; try { s = await simX(asList(ix), signers, read); } catch (e: any) { s = { err: `THROW ${`${e?.message ?? e}`.slice(0, 160)}`, accts: [] }; }
  for (const [name, mut, f] of checks) {
    if (s.err !== null || s.accts.length !== read.length || s.accts.some((a) => !a)) { check(`${id}.${name}`, false, `${what} {${mut}}: ${show(s.err)}${s.err === null ? " (no account data returned)" : ""} (want LANDS)`); continue; }
    const [ok, d] = f(s.accts as Buffer[]); check(`${id}.${name}`, ok, `${what} {${mut}}: ${d}`);
  }
}
async function guard(name: string, fn: () => Promise<void>) { if (ONLY.length && !ONLY.includes(name)) return; try { await fn(); } catch (e: any) { check(`${name}.fatal`, false, `${e?.message ?? e} ${(e?.logs ?? []).slice(-3).join(" | ")}`); } }

// ------------------------------------------------------------------ market builder (as findings10)
const [PFEED, PBUMP] = pushFeedOf(FEED_ID);
async function writeFeed(priceE6: bigint) {
  const { slot, unixTs } = await clusterClock(conn);
  await localSetFeed(conn, PFEED, mockPythBytes({ authority: PFEED, feedId: FEED_ID.toString("hex"), priceE6, confE6: (priceE6 * 4n) / 10_000n, publishTime: unixTs, postedSlot: slot - 1n }));
}
const PRICE0 = 100_000_000n;
const LPARAMS: LaunchParams = { initPrice: PRICE0, imBps: 1000n, mmBps: 500n, liqFeeBps: 50n, tradeFeeBps: 10n, maxMoveBps: 50n, maxOi: 10_000_000_000n, maxStaleness: V7_MAX_STALENESS, minMm: 1000n };
let FEED_TYPE = 0;
type LCfg = { cfg: PublicKey; registry: PublicKey };
const launcherCfg = (): Promise<LCfg> => initLauncherV7({ send: sendRaw, newProgAcct, lp: LP, P, DEX, IM, OA, PVP, funder: funder.publicKey, protocolOwner: Keypair.generate(), feedOwner: MOCK_PYTH,
  pfeed: PFEED, pbump: PBUMP, protocolBps: 2000n, bufferBps: 1200n, lpBps: 0n, minTradeFeeBps: 5n, bufCooldown: 0n, bufDelay: 0n });
async function launch(lcfg: LCfg, creator: Keypair) {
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
  return { rec: rec.kp.publicKey, mkt: mkt.kp.publicKey, pool, adp: adp.publicKey };
}

// ------------------------------------------------------------------ layouts (Companions/BufferTranche.lean CfgOff / RecOff)
const CFG_SIZE = 480, REC_SIZE = 104, IMREC_SIZE = MODULE_INS_RECEIPT_SIZE;
const CO = { gainBps: 360, sv: 400, claim: 408, jv: 416, ss: 424, jPending: 432, jUnlock: 440, lastSync: 448, jclaim: 464, jReqSlot: 472 } as const;
const RO = { shares: 72, pending: 80, unlock: 88, capVal: 96 } as const;
const u64 = (b: Buffer, o: number) => b.readBigUInt64LE(o);
type CfgSet = Partial<Record<keyof typeof CO, bigint>>;
const cfgWith = (s: CfgSet) => (b: Buffer) => { let c = Buffer.from(b); for (const [k, v] of Object.entries(s)) c = withU64(c, CO[k as keyof typeof CO], v as bigint); return c; };
const recFull = (cfg: PublicKey, owner: PublicKey, f: { shares?: bigint; pending?: bigint; unlock?: bigint; capVal?: bigint } = {}) => {
  const b = Buffer.alloc(REC_SIZE); b.writeUInt32LE(0x52525442, 0); cfg.toBuffer().copy(b, 8); owner.toBuffer().copy(b, 40);
  b.writeBigUInt64LE(f.shares ?? 0n, RO.shares); b.writeBigUInt64LE(f.pending ?? 0n, RO.pending); b.writeBigUInt64LE(f.unlock ?? 0n, RO.unlock); b.writeBigUInt64LE(f.capVal ?? 0n, RO.capVal); return b; };
const ceilDiv = (a: bigint, b: bigint) => (a + b - 1n) / b;

const PARAMS: TrParams = { seniorGainBps: 8000n, juniorMinBps: 2000n, exitDelay: 100n, exitMode: 0n, minDeposit: 1_000_000n, exitWindow: 25n };
const D = PARAMS.exitDelay, W = PARAMS.exitWindow;
/** W2: a long notice / release window (D + W = 125000 slots, far above the simnet slot) and minDeposit 1 */
const PARAMS2: TrParams = { seniorGainBps: 8000n, juniorMinBps: 2000n, exitDelay: 100_000n, exitMode: 0n, minDeposit: 1n, exitWindow: 25_000n };

async function main() {
  console.log(`btranche FINDINGS-11 e2e (ABI ${ABI}): RPC ${RPC} tranche ${BT.toBase58()}`);
  FEED_TYPE = (await acct(TOLY_BTC_ADP))[5];
  const creator = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate(), zed = Keypair.generate();
  await sendRaw([creator, alice, bob, zed].map((k) => SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 50_000_000 })), []);
  const [PINS] = derivePinsPda(BT);
  await sendRaw([initPins(BT, { authority: funder.publicKey, percProg: P, imProg: IM, launcherProg: LP })], []);
  const pinsB = await acct(PINS);

  // ================= main world (as findings10): exitDelay 100, exitWindow 25, junior 40, alice 100, bob 50
  await writeFeed(PRICE0);
  const lcfg = await launcherCfg();
  const L = await launch(lcfg, creator);
  const trCfg = await newProgAcct(BT, CFG_SIZE); const [PDA] = deriveTranchePda(BT, trCfg.kp.publicKey);
  const staging = await tokFor(PDA);
  const tok: Record<string, PublicKey> = {};
  for (const [n, k] of Object.entries({ creator, alice, bob, zed })) { tok[n] = await tokFor(k.publicKey); await mintTo(conn, funder, MINT, tok[n], funder, 1_000_000_000n, [], { commitment: "confirmed" }); }
  const imRec = await newProgAcct(IM, IMREC_SIZE);
  const verify = await trancheVerifyAccounts(conn, L.rec);
  const initArgs = { prog: BT, percProg: P, imProg: IM, pool: L.pool, market: L.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: L.rec, juniorOwner: creator.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS, verify };
  await sendRaw([trCfg.ix, imRec.ix, initTranche({ ...initArgs, cfg: trCfg.kp.publicKey, staging, imReceipt: imRec.kp.publicKey })], [trCfg.kp, imRec.kp, creator]);
  const env: TrEnv = { prog: BT, cfg: trCfg.kp.publicKey, staging, imReceipt: imRec.kp.publicKey, pool: L.pool, dex: DEX, market: L.mkt, mint: MINT, dexVault: VAULT, tokenProgram: TOKEN_PROGRAM, imProg: IM, percProg: P };
  await sendRaw([depositJunior(env, { owner: creator.publicKey, sourceToken: tok.creator, amount: 40_000_000n, imReceiptSigner: true })], [creator, imRec.kp]);
  const recA = await newProgAcct(BT, REC_SIZE), recB = await newProgAcct(BT, REC_SIZE);
  await sendRaw([recA.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recA.kp.publicKey, freshReceipt: true, owner: alice.publicKey, sourceToken: tok.alice, amount: 100_000_000n })], [recA.kp, alice]);
  await sendRaw([recB.ix, depositSenior(env, { minShares: 0n, minJunior: 0n, receipt: recB.kp.publicKey, freshReceipt: true, owner: bob.publicKey, sourceToken: tok.bob, amount: 50_000_000n })], [recB.kp, bob]);
  const RA = recA.kp.publicKey, RB = recB.kp.publicKey;
  /** `now` as the program sees it in a simulation: a JuniorNotice stores jUnlock = now + 2D + 2W */
  const nowSim = async () => {
    const s = await simX([juniorNotice(BT, env.cfg, { owner: creator.publicKey, amount: 1n })], [creator], [env.cfg]);
    if (s.err || !s.accts[0]) throw new Error(`clock probe refused: ${s.err}`); return u64(s.accts[0], CO.jUnlock) - 2n * D - 2n * W;
  };

  // ================= Y1 InitTranche (Op 0) on the launched market: a fresh cfg / IM receipt / staging per row
  // keys: 0 cfg 1 percProg 2 imProg 3 pool 4 mkt 5 dex 6 mint 7 lProg 8 mrec 9 jOwner 10 staging 11 imRec 12 tranchePda 13 tokProg 14 pins 15 lcfg 16 oc 17 f0 [18 f1]
  await guard("Y1", async () => {
    await writeFeed(PRICE0);
    const kit = async (o: { params?: Partial<TrParams>; legs?: PublicKey[] } = {}) => {
      const cfgK = Keypair.generate(), imK = Keypair.generate(), stg = rnd(); const [pda] = deriveTranchePda(BT, cfgK.publicKey);
      await setAcct(cfgK.publicKey, BT, Buffer.alloc(CFG_SIZE)); await setAcct(imK.publicKey, IM, Buffer.alloc(IMREC_SIZE)); await setAcct(stg, TOKEN_PROGRAM, tokBytes(MINT, pda));
      const ix = initTranche({ ...initArgs, params: { ...PARAMS, ...(o.params ?? {}) }, verify: o.legs ? { ...verify, legs: o.legs } : verify, cfg: cfgK.publicKey, staging: stg, imReceipt: imK.publicKey });
      return { ix, s: [cfgK, imK, creator], cfg: cfgK.publicKey };
    };
    let k = await kit(); await row("Y1.baseline", "", "a valid InitTranche (second tranche on the market)", k.ix, k.s, null);
    // checkInitParams (1545) at equality: each bound is inclusive
    k = await kit({ params: { seniorGainBps: 10_000n } }); await row("Y1.gain-bps-10000", "M138", "seniorGainBps = BPS_DEN", k.ix, k.s, null);
    k = await kit({ params: { juniorMinBps: 10_000n } }); await row("Y1.min-bps-10000", "M139", "juniorMinBps = BPS_DEN", k.ix, k.s, null);
    k = await kit({ params: { exitDelay: 1_512_000n } }); await row("Y1.delay-max", "M140", "exitDelay = MAX_DELAY 1512000", k.ix, k.s, null);
    k = await kit({ params: { minDeposit: 1n } }); await row("Y1.min-deposit-1", "M141", "minDeposit = 1", k.ix, k.s, null);
    // 1686 lastSync (write-only field): stamped with the slot; compared with a JuniorNotice of the main tranche in the same transaction
    k = await kit();
    await srow("Y1.init-lastsync", "InitTranche + a main-tranche JuniorNotice in one transaction", [k.ix, juniorNotice(BT, env.cfg, { owner: creator.publicKey, amount: 1n })], k.s, [k.cfg, env.cfg],
      [["stamp", "M234", ([c, m]) => { const a = u64(c, CO.lastSync), b = u64(m, CO.jUnlock) - 2n * D - 2n * W; return [a === b && a > 0n, `new cfg lastSync ${a}, slot ${b}`]; }]]);
    // 1633 `dataLen mrec >= 208` at equality [forged: the launcher creates 272 B records only]; verifiedNow reads offsets below 208
    const mrecB = await acct(L.rec);
    k = await kit(); await row("Y1.mrec-208", "M194", "[forged] launcher-owned record copy cut to exactly 208 B", setKey(k.ix, 8, await forge(LP, mrecB.subarray(0, 208))), k.s, null);
    // 1640 `n >= 19` passed to verifiedNow as hasF1: only read for an adapter cfg with FLAG_HAS_QUOTE [books: a two-leg oracle cfg]. With 19 accounts
    // the head goes on to read the quote leg (account 18, not the cfg's quote feed: a launcher refusal); `n > 19` refuses NotEnoughAccountKeys (Launcher 2308)
    await withPatch([{ key: verify.oracleCfg, f: (b) => withU8(b, 7, b[7] | 1) }], async () => {
      k = await kit({ legs: [...verify.legs, rnd()] });
      const s = await simX(asList(k.ix), k.s);
      check("Y1.two-leg-19-accounts", s.err !== null && s.err !== "NotEnoughAccountKeys" && s.err.startsWith("Custom:"),
        `[books] oracle cfg with FLAG_HAS_QUOTE, 19 accounts {M201}: ${show(s.err)} (want a launcher oracle refusal, not NotEnoughAccountKeys)`);
    });
    // checkPins (1278-1282) and the `!= progId` pins (1605, 1632) [forged: the canonical pins PDA is created only by InitPins, 104 B, magic BPIN, ids != this program]
    await withPatch([{ key: PINS, f: (b) => b, owner: NOWHERE }], async () => { k = await kit(); await row("Y1.pins-foreign", "M094", "[forged] canonical pins owned by another program", k.ix, k.s, C(BERR.badPins)); });
    await withPatch([{ key: PINS, f: (b) => Buffer.concat([b, Buffer.alloc(8)]) }], async () => { k = await kit(); await row("Y1.pins-long", "M096", "[forged] canonical pins 112 B", k.ix, k.s, C(BERR.badPins)); });
    await withPatch([{ key: PINS, f: (b) => withU8(b, 0, b[0] ^ 1) }], async () => { k = await kit(); await row("Y1.pins-magic", "M098", "[forged] canonical pins, magic changed", k.ix, k.s, C(BERR.badPins)); });
    await withPatch([{ key: PINS, f: (b) => withKey(b, 8, BT) }], async () => {
      k = await kit(); await row("Y1.pins-perc-self", "M160", "[forged] pins name this program as Core; percProg = this program", setKey(k.ix, 1, BT), k.s, C(BERR.progMismatch)); });
    await withPatch([{ key: PINS, f: (b) => withKey(b, 72, BT) }], async () => {
      k = await kit(); await row("Y1.pins-launcher-self", "M193", "[forged] pins name this program as launcher; lProg = this program, record = a copy owned by it",
        setKey(setKey(k.ix, 7, BT), 8, await forge(BT, mrecB)), k.s, C(BERR.progMismatch)); });
    if (!(await acct(PINS)).equals(pinsB)) throw new Error("pins not restored");
  });

  // ================= W2: a second market and tranche (exitDelay 100000, exitWindow 25000, minDeposit 1); junior 30 USDC, no senior yet
  const L2 = await launch(lcfg, creator);
  const trCfg2 = await newProgAcct(BT, CFG_SIZE); const [PDA2] = deriveTranchePda(BT, trCfg2.kp.publicKey);
  const staging2 = await tokFor(PDA2); const imRec2 = await newProgAcct(IM, IMREC_SIZE);
  await sendRaw([trCfg2.ix, imRec2.ix, initTranche({ ...initArgs, params: PARAMS2, pool: L2.pool, market: L2.mkt, record: L2.rec, verify: await trancheVerifyAccounts(conn, L2.rec),
    cfg: trCfg2.kp.publicKey, staging: staging2, imReceipt: imRec2.kp.publicKey })], [trCfg2.kp, imRec2.kp, creator]);
  const env2: TrEnv = { ...env, cfg: trCfg2.kp.publicKey, staging: staging2, imReceipt: imRec2.kp.publicKey, pool: L2.pool, market: L2.mkt };
  await sendRaw([depositJunior(env2, { owner: creator.publicKey, sourceToken: tok.creator, amount: 30_000_000n, imReceiptSigner: true })], [creator, imRec2.kp]);
  const freshRec = async () => { const kp = Keypair.generate(); await forge(BT, Buffer.alloc(REC_SIZE), kp); return kp; };

  // ================= Y2 W2 before its first senior (jPending = jUnlock = 0, seniorShares = 0; now <= D + W)
  await guard("Y2", async () => {
    // 1158 `ju > 0`: with no notice (jp = ju = 0) an amount-0 withdrawal is refused there; `ju >= 0` passes 1158 and 1160 (now - 0 <= D + W) and stops at 2063
    await row("Y2.withdraw-0-no-notice", "M069", "W2 creator withdraws 0 with no notice", juniorWithdrawUnsafe(env2, { owner: creator.publicKey, destToken: tok.creator, amount: 0n }), [creator], C(BERR.noticeRequired));
    // 1787 re-seed `credit > DEAD_SHARES` at equality: a first deposit whose credit is exactly 1000 (pool price 1)
    let f = await freshRec();
    await row("Y2.reseed-credit-1000", "M268 M269", "W2 first senior deposit of 1000 atoms (credit = DEAD_SHARES)",
      depositSenior(env2, { receipt: f.publicKey, freshReceipt: true, owner: zed.publicKey, sourceToken: tok.zed, amount: 1000n, minShares: 0n, minJunior: 0n }), [zed, f], C(BERR.belowMin));
    // 1170 `jp > 0 && ju > 0`: no notice, so the release check is skipped; negated, it runs with ju = 0 and refuses while now <= D + W
    f = await freshRec();
    await row("Y2.deposit-no-notice", "M076", "W2 first senior deposit of 2 USDC, no notice",
      depositSenior(env2, { receipt: f.publicKey, freshReceipt: true, owner: zed.publicKey, sourceToken: tok.zed, amount: 2_000_000n, minShares: 0n, minJunior: 0n }), [zed, f], null);
  });
  const recZ2 = await newProgAcct(BT, REC_SIZE); const RZ2 = recZ2.kp.publicKey;
  await sendRaw([recZ2.ix, depositSenior(env2, { minShares: 0n, minJunior: 0n, receipt: RZ2, freshReceipt: true, owner: zed.publicKey, sourceToken: tok.zed, amount: 5_000_000n })], [recZ2.kp, zed]);

  // ================= alice's exit ticket and the creator's junior notice on the main tranche, then the clock is paused
  await sendRaw([requestExit(env, { receipt: RA, owner: alice.publicKey, shares: 10_000_000n })], [alice]);
  await sendRaw([juniorNotice(BT, env.cfg, { owner: creator.publicKey, amount: 1_000_000n })], [creator]);
  const UA = u64(await acct(RA), RO.unlock), JU = u64(await acct(env.cfg), CO.jUnlock);
  await rpc("surfnet_pauseClock", []);
  try {
    const N0 = await nowSim();
    console.log(`world: main tranche ${env.cfg.toBase58()} (ticket unlock ${UA}, notice usable ${JU}..${JU + D + W}), W2 ${env2.cfg.toBase58()}; paused at slot ${N0}`);
    if (!(N0 < UA && UA + W < JU)) throw new Error(`slot order: now ${N0} unlock ${UA} jUnlock ${JU}`);

    // ================= Y3 the main tranche at slot N0 (before the ticket matures, no live release)
    await guard("Y3", async () => {
      // write-only stamps: 1065 lastSync (Sync) and 2125 jReqSlot (JuniorNotice), against the jUnlock = now + 2D + 2W of a notice in the same transaction
      await srow("Y3.sync-lastsync", "Sync + JuniorNotice in one transaction", [sync(env), juniorNotice(BT, env.cfg, { owner: creator.publicKey, amount: 1_000_000n })], [creator], [env.cfg],
        [["stamp", "M064", ([c]) => { const a = u64(c, CO.lastSync), b = u64(c, CO.jUnlock) - 2n * D - 2n * W; return [a === b, `lastSync ${a}, slot ${b}`]; }]]);
      await srow("Y3.notice-reqslot", "JuniorNotice", juniorNotice(BT, env.cfg, { owner: creator.publicKey, amount: 1_000_000n }), [creator], [env.cfg],
        [["stamp", "M400", ([c]) => { const a = u64(c, CO.jReqSlot), b = u64(c, CO.jUnlock) - 2n * D - 2n * W; return [a === b, `jReqSlot ${a}, slot ${b}`]; }]]);
      await row("Y3.request-0", "M313", "bob requests an exit of 0 shares", requestExit(env, { receipt: RB, owner: bob.publicKey, shares: 0n }), [bob], C(BERR.badParams));
      await row("Y3.cancel-nothing", "M331 M332", "bob cancels with no ticket", cancelExit(BT, env.cfg, { receipt: RB, owner: bob.publicKey }), [bob], C(BERR.nothingPending));
      await srow("Y3.cancel-clears", "alice cancels her ticket", cancelExit(BT, env.cfg, { receipt: RA, owner: alice.publicKey }), [alice], [RA],
        [["unlock", "M334", ([r]) => [u64(r, RO.unlock) === 0n, `receipt unlock ${u64(r, RO.unlock)} (want 0)`]]]);
      // 1800 `minted >= minShares` at equality: minted measured by a first simulation
      const dep = (minShares: bigint, minJunior = 0n) => depositSenior(env, { receipt: RB, freshReceipt: false, owner: bob.publicKey, sourceToken: tok.bob, amount: 1_000_000n, minShares, minJunior });
      const s0 = await simX([dep(0n)], [bob], [RB]); if (s0.err || !s0.accts[0]) throw new Error(`bob deposit probe: ${s0.err}`);
      const minted = u64(s0.accts[0], RO.shares) - u64(await acct(RB), RO.shares);
      await row("Y3.min-shares-equal", "M279", `bob deposits 1 USDC with minShares = the ${minted} shares it mints`, dep(minted), [bob], null);
      await row("Y3.min-shares-over", "", `minShares = ${minted + 1n}`, dep(minted + 1n), [bob], C(BERR.minSharesNotMet));
      await row("Y3.min-junior-over", "M285", "minJunior = u64 max", dep(0n, U64_MAX), [bob], C(BERR.juniorBelowMin));
      // 1897 / 1972 `x <= ss` and 1967 `x <= rec.shares` [forged: receipts hold at most seniorShares - DEAD_SHARES; pending <= shares]
      const ss = u64(await acct(env.cfg), CO.ss);
      const fake = (f: Parameters<typeof recFull>[2]) => forge(BT, recFull(env.cfg, bob.publicKey, f));
      await row("Y3.request-all-ss", "M318", `[forged] bob's receipt holds all ${ss} senior shares; he requests all`, requestExit(env, { receipt: await fake({ shares: ss }), owner: bob.publicKey, shares: ss }), [bob], null);
      await row("Y3.request-over-ss", "M319", "[forged] receipt holds seniorShares + 1; request all", requestExit(env, { receipt: await fake({ shares: ss + 1n }), owner: bob.publicKey, shares: ss + 1n }), [bob], C(BERR.birthMismatch));
      const ce = async (f: Parameters<typeof recFull>[2]) => completeExitUnsafe(env, { receipt: await fake({ unlock: N0, capVal: 1n, ...f }), owner: bob.publicKey, destToken: tok.bob });
      await row("Y3.complete-over-shares", "M348", "[forged] live ticket of 1 USDC on a receipt with 0 shares", await ce({ shares: 0n, pending: 1_000_000n, capVal: 1_000_000n }), [bob], C(BERR.insufficient));
      await row("Y3.complete-all-ss", "M349", "[forged] live ticket for all seniorShares (cap 1 atom)", await ce({ shares: ss, pending: ss }), [bob], null);
      await row("Y3.complete-over-ss", "M350", "[forged] live ticket for seniorShares + 1", await ce({ shares: ss + 1n, pending: ss + 1n }), [bob], C(BERR.birthMismatch));
      // 2141 MAGIC_CLOSED: a receipt closed and re-used as a fresh one in the same transaction
      const zr = Keypair.generate(); await forge(BT, recFull(env.cfg, zed.publicKey), zr);
      await row("Y3.close-then-reuse", "M413", "zed closes an empty receipt and deposits into it as a fresh receipt in the same transaction",
        [closeReceipt(BT, { receipt: zr.publicKey, owner: zed.publicKey }),
          depositSenior(env, { receipt: zr.publicKey, freshReceipt: true, owner: zed.publicKey, sourceToken: tok.zed, amount: 1_000_000n, minShares: 0n, minJunior: 0n })], [zed, zr], C(PERR.invalidMagic));
    });

    // ================= Y4 W2 at chosen books (slot N0; W2's D + W = 125000)
    await guard("Y4", async () => {
      const w2 = async () => { const c = await acct(env2.cfg), r = await acct(env2.imReceipt), p = await acct(env2.pool), m = await acct(env2.market);
        const R = u64(r, InsRecOff.shares), T = u64(p, InsPoolOff.totalShares), B = u64(m, MktOff.buffer);
        return { c, R, T, B, v: (R * B) / T, ss: u64(c, CO.ss), sv: u64(c, CO.sv), jv: u64(c, CO.jv) }; };
      const s0 = await w2();
      console.log(`W2 books: R ${s0.R} T ${s0.T} B ${s0.B} NAV ${s0.v}; sv ${s0.sv} jv ${s0.jv} ss ${s0.ss}`);
      if (s0.B !== s0.T || s0.sv + s0.jv !== s0.v || s0.ss <= 1000n) throw new Error("W2 books are not at pool price 1 / consistent");
      const v = s0.v, R = s0.R, T = s0.T;
      const CFG2 = env2.cfg, MKT2 = env2.market;
      const dz = (amount: bigint) => depositSenior(env2, { receipt: RZ2, freshReceipt: false, owner: zed.publicKey, sourceToken: tok.zed, amount, minShares: 0n, minJunior: 0n });
      const jw = (amount: bigint) => juniorWithdrawUnsafe(env2, { owner: creator.publicKey, destToken: tok.creator, amount });
      const atCfg = (s: CfgSet, fn: () => Promise<void>, mkt?: (b: Buffer) => Buffer) => withPatch([{ key: CFG2, f: cfgWith(s) }, ...(mkt ? [{ key: MKT2, f: mkt }] : [])], fn);

      // 1055 the settle wrap guard [forged: seniorGainBps > 10000 is refused by checkInitParams]: a 1 USDC gain whose senior part wraps `claim + sg`
      { const G = 1_000_000n, sv = 1_000_000n, target = (1n << 64n) - sv + 5n, bps = ceilDiv(target * 10_000n, G);
        await atCfg({ ss: 2000n, sv, claim: sv, jv: v - sv - G, jclaim: v - sv - G, gainBps: bps }, () =>
          row("Y4.settle-wrap", "M058 M059", `[forged] seniorGainBps ${bps}: Sync of a 1 USDC gain wraps claim`, sync(env2), [], "ArithmeticOverflow")); }
      // 1715-1720 the price guard at both boundaries [books: a senior class priced at ~9999 per share, ss 1001]; credit 10000 (pool price 1)
      const pg = (sv: bigint, id: string, mut: string, want: string | null, what: string) =>
        atCfg({ ss: 1001n, sv, claim: sv, jv: v - sv, jclaim: v - sv, jPending: 0n, jUnlock: 0n }, () => row(id, mut, `[books] sv ${sv}, ss 1001, deposit 10000: ${what}`, dz(10_000n), [zed], want));
      await pg(9999n * 1001n, "Y4.price-guard-equal", "M243 M245", null, "qa = credit/10000 = 1 and t = credit - qa*10000 = 0");
      await pg(9998n * 1001n, "Y4.price-guard-stage1", "M244 M277", C(BERR.priceGuard), "qa 2 > credit/10000 = 1");
      await pg(9999n * 1001n - 1n, "Y4.price-guard-stage2", "M246 M277", C(BERR.priceGuard), "qa 1, t 10 > 0");
      // 1791 `sv > 0` [books: a loss took the whole senior class (the tranche's floor NAV fell below the junior while IM's buffer stayed > 0) and
      // 2000 shares remain; the claim is untouched by losses]; without it the deposit stops at the deficit guard 1794 instead
      await atCfg({ ss: 2000n, sv: 0n, claim: 1_000_000n, jv: v, jclaim: v }, () =>
        row("Y4.wiped-out", "M271", "[books] seniorShares 2000, sv 0, claim 1 USDC: deposit 1 USDC", dz(1_000_000n), [zed], C(BERR.wipedOut)));
      // 1780 birth guard [forged: seniorShares 0 with sv > 0]
      await atCfg({ ss: 0n, sv: 5n, claim: 0n, jv: v - 5n, jclaim: v - 5n }, () => row("Y4.birth-ss0", "M265 M266", "[forged] seniorShares 0, sv 5: deposit 1 USDC", dz(1_000_000n), [zed], C(BERR.birthMismatch)));
      // 1796 `m > 0` [books: share price 1e7 / 1001 ~ 9990 > credit 100]
      await atCfg({ ss: 1001n, sv: 10_000_000n, claim: 10_000_000n, jv: v - 10_000_000n, jclaim: v - 10_000_000n }, () =>
        row("Y4.mint-0", "M275", "[books] sv 1e7, ss 1001: deposit 100 atoms (0 shares)", dz(100n), [zed], C(BERR.belowMin)));
      // 1497 `credit > 0` [books: pool price below 1 (a charged buffer)]: a 1-atom junior deposit mints 1 IM share but moves the floor NAV by 0
      { let Bp = -1n;
        for (let b = (T * 6n) / 10n; b < T && Bp < 0n; b++) { const m = T / b; if (m < 1n) continue; const v0 = (R * b) / T, v1 = ((R + m) * (b + 1n)) / (T + m); if (v1 === v0) Bp = b; }
        if (Bp < 0n) throw new Error("no buffer value with credit 0");
        await withPatch([{ key: MKT2, f: (b) => withU64(b, MktOff.buffer, Bp) }], () =>
          row("Y4.credit-0", "M128 M129", `[books] Market.buffer ${Bp} < IM shares ${T}: the creator deposits 1 atom junior (NAV +0)`,
            depositJunior(env2, { owner: creator.publicKey, sourceToken: tok.creator, amount: 1n }), [creator], C(BERR.belowMin))); }
      // 1521 `ims > 0` [books: pool price 2]: a 1-atom junior withdrawal burns 0 IM shares (notice usable: jPending 1, jUnlock 1)
      await atCfg({ jPending: 1n, jUnlock: 1n }, () => row("Y4.dust-exit", "M131", "[books] Market.buffer = 2 x IM shares: the creator withdraws 1 atom", jw(1n), [creator], C(BERR.dustExit)),
        (b) => withU64(b, MktOff.buffer, 2n * T));
      // 1522 `ims <= receipt shares` at equality [books: only the junior and the dead shares left; usable notice for all of it]: burns every IM share
      if (v !== R) throw new Error(`W2 NAV ${v} != IM shares ${R}`);
      await atCfg({ ss: 1000n, sv: 0n, claim: 0n, jv: v, jclaim: v, jPending: v, jUnlock: 1n }, () =>
        row("Y4.burn-all-im-shares", "M133", `[books] junior only: the creator withdraws all ${v} (= the tranche's IM shares)`, jw(v), [creator], null));
      // 2006 OPEN gate `seniorShares <= DEAD_SHARES` at equality [books: an open position (oiLong 1), only the dead shares left]: no notice, so 1084 after the gate
      await atCfg({ ss: 1000n }, () => row("Y4.open-gate-dead-shares", "M362", "[books] OPEN market, seniorShares 1000, no notice: withdraw 1", jw(1n), [creator], C(BERR.noticeRequired)),
        (b) => withU64(b, MktOff.oiLong, 1n));
      // 2068-2072 FINAL fold [books: RESOLVED market, only the dead shares (value 1000), a junior deficit of 5 USDC]: the post-state ledger
      { const a = 1_000_000n, sv0 = 1000n, jv0 = v - sv0, jc0 = v - sv0 + 5_000_000n;
        const jv1 = jv0 + sv0, jc1 = jc0 + sv0, jvA = jv1 - a, jcCut = jc1 - ceilDiv(a * jc1, jv1), jcA = jcCut >= jvA ? jcCut : jvA;
        await atCfg({ ss: 1000n, sv: sv0, claim: sv0, jv: jv0, jclaim: jc0, jPending: 0n, jUnlock: 0n }, () =>
          srow("Y4.final-fold", "[books] RESOLVED market, dead shares worth 1000, junior deficit 5 USDC: the creator withdraws 1 USDC", jw(a), [creator], [CFG2], [
            ["sv", "M377", ([c]) => [u64(c, CO.sv) === 0n, `sv ${u64(c, CO.sv)} (want 0)`]],
            ["claim", "M378", ([c]) => [u64(c, CO.claim) === 0n, `claim ${u64(c, CO.claim)} (want 0)`]],
            ["jv", "M375", ([c]) => [u64(c, CO.jv) === jvA, `jv ${u64(c, CO.jv)} (want ${jvA})`]],
            ["jclaim", "M376 M375", ([c]) => [u64(c, CO.jclaim) === jcA, `jclaim ${u64(c, CO.jclaim)} (want ${jcA})`]],
          ]), (b) => withU8(b, MktOff.status, 2)); }
      // 2074 `amount <= jv` [books: a notice larger than jv]: jv + 1 is within the tranche's NAV, so exitIm alone would not refuse it
      await atCfg({ jPending: 1n << 62n, jUnlock: 1n }, () => row("Y4.withdraw-over-jv", "M380", `[books] usable notice of 2^62: the creator withdraws jv + 1 = ${s0.jv + 1n}`, jw(s0.jv + 1n), [creator], C(BERR.insufficient)));
      // 2090 the jv store [books: pool price 2, a senior deficit of 10]: withdrawing 3 burns 1 IM share and pays 2; the final Sync gives the 1-atom
      // remainder to the senior deficit, so jv ends at jv - 3 (without the store, the final Sync charges only the 2 paid and jv ends at jv - 2)
      { const v2 = (R * 2n * T) / T, sv = 10_000_000n, jv = v2 - sv;
        await atCfg({ sv, claim: sv + 10n, jv, jclaim: jv, jPending: 3n, jUnlock: 1n }, () =>
          srow("Y4.withdraw-jv-store", "[books] Market.buffer = 2 x IM shares, senior deficit 10: the creator withdraws 3", jw(3n), [creator], [CFG2], [
            ["jv", "M387", ([c]) => [u64(c, CO.jv) === jv - 3n, `jv ${u64(c, CO.jv)} (want ${jv - 3n})`]],
            ["sv", "M387", ([c]) => [u64(c, CO.sv) === sv + 1n, `sv ${u64(c, CO.sv)} (want ${sv + 1n})`]],
          ]), (b) => withU64(b, MktOff.buffer, 2n * T)); }
      const s1 = await w2(); if (!s1.c.equals(s0.c) || s1.B !== s0.B) throw new Error("W2 not restored");
    });

    // ================= Y5 the main tranche at exact slots
    // forward-only time travel to an exact simulation slot (the offset between the travel target and the slot a simulation sees is measured, not assumed)
    let off = 0n;
    const travel = async (target: bigint) => {
      for (let i = 0; i < 4; i++) {
        await rpc("surfnet_timeTravel", [{ absoluteSlot: Number(target - off) }]);
        const n = await nowSim(); if (n === target) return;
        if (n > target) throw new Error(`clock at ${n}, past ${target}`);
        off += n - target;
      }
      throw new Error(`clock did not reach ${target}`);
    };
    const ceA = await completeExit(conn, env, { receipt: RA, owner: alice.publicKey, destToken: tok.alice });
    const jwM = (amount: bigint) => juniorWithdraw(conn, env, { owner: creator.publicKey, destToken: tok.creator, amount });
    const depB = depositSenior(env, { receipt: RB, freshReceipt: false, owner: bob.publicKey, sourceToken: tok.bob, amount: 1_000_000n, minShares: 0n, minJunior: 0n });
    await guard("Y5", async () => {
      await travel(UA);
      await row("Y5.ticket-at-unlock", "M081", `alice completes at slot ${UA} = unlock`, ceA, [alice], null);
      await srow("Y5.complete-clears", "alice completes at unlock", ceA, [alice], [RA], [
        ["unlock", "M356", ([r]) => [u64(r, RO.unlock) === 0n, `receipt unlock ${u64(r, RO.unlock)} (want 0)`]],
        ["capval", "M357", ([r]) => [u64(r, RO.capVal) === 0n, `receipt capVal ${u64(r, RO.capVal)} (want 0)`]]]);
      await travel(UA + W);
      await row("Y5.ticket-at-window-end", "M083", `alice completes at slot ${UA + W} = unlock + exitWindow`, ceA, [alice], null);
      await row("Y5.request-at-window-end", "M086", "alice requests a new exit at unlock + exitWindow (her ticket is still live)", requestExit(env, { receipt: RA, owner: alice.publicKey, shares: 1_000_000n }), [alice], C(BERR.exitPending));
      await travel(JU);
      await row("Y5.notice-at-unlock", "M072", `the creator withdraws the announced 1 USDC at slot ${JU} = jUnlock`, await jwM(1_000_000n), [creator], null);
      await srow("Y5.notice-used-up", "the creator withdraws the whole notice at jUnlock", await jwM(1_000_000n), [creator], [env.cfg], [
        ["jpending", "M384", ([c]) => [u64(c, CO.jPending) === 0n, `jPending ${u64(c, CO.jPending)} (want 0)`]],
        ["junlock", "M385", ([c]) => [u64(c, CO.jUnlock) === 0n, `jUnlock ${u64(c, CO.jUnlock)} (want 0)`]]]);
      await row("Y5.deposit-at-release-start", "M077 M080 M286 M076", "bob deposits 1 USDC at jUnlock (release usable)", depB, [bob], C(BERR.releaseWindow));
      await travel(JU + D + W);
      await row("Y5.notice-at-window-end", "M073", `the creator withdraws at slot ${JU + D + W} = jUnlock + exitDelay + exitWindow`, await jwM(1_000_000n), [creator], null);
      await row("Y5.deposit-at-release-end", "M078", "bob deposits at jUnlock + exitDelay + exitWindow", depB, [bob], C(BERR.releaseWindow));
      await travel(JU + D + W + 1n);
      await row("Y5.notice-expired", "M074", "the creator withdraws one slot after the notice expired", await jwM(1_000_000n), [creator], C(BERR.noticeRequired));
      await row("Y5.deposit-after-release", "M079", "bob deposits one slot after the release window", depB, [bob], null);
    });
  } finally { await rpc("surfnet_resumeClock", []); }

  const failed = rows.filter((x) => !x.ok).length;
  const famSum = (p: string) => { const rs = rows.filter((x) => fam(x.id) === p); return `${p}: ${rs.filter((x) => x.ok).length}/${rs.length}${rs.some((x) => !x.ok) ? " RED" : " green"}`; };
  const summary = ["Y1", "Y2", "Y3", "Y4", "Y5"].filter((p) => rows.some((x) => fam(x.id) === p)).map(famSum).join("; ");
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, tranche: BT.toBase58(), rows, passed: rows.length - failed, failed, summary }, null, 1));
  console.log(`\nfamilies: ${summary}`);
  console.log(`\nBTRANCHE FINDINGS-11 E2E (ABI ${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE FINDINGS-11 E2E (ABI ${ABI}): fatal`); process.exit(1); });
