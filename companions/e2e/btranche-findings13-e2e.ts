/**
 * BufferTranche FINDINGS-13 e2e (add-on checklist item 4, lane addon-mutants): rows for the 35 mutants of the appended classes Q J K R
 * (ci/btranche-mutants.tsv M468..M719) that survive main, f10, f11 and f12. The ones no row can kill are argued in btranche-f13-equivalent.tsv;
 * the kill table (each kill run on the mutant's own ELF) is btranche-f13-kills.tsv. ONE simnet session, families in run order:
 *   W0  InitPins with the pins PDA prefunded with exactly PINS_RENT and an upgrade authority whose account carries data (2198 `<`)
 *   W1  InitTranche on market A: the lower parameter bounds at equality (1546), a 19th account that duplicates the 18th (1583 / 1589),
 *       a wrong token program (1649)
 *   W2  tranche A (juniorMinBps 3000): the cushion at floor(jv * 10000 / 3000) on the first senior deposit (1142), a wrong token program
 *       on DepositSenior (1460)
 *   W3  tranche A, [forged] pool / market bytes: NAV and gate liveness tests (956, 961, 963, 1129, 1131)
 *   W4  tranche A, a donation whose senior part `rem * 8000 / 10000` is not whole: Sync rounds it down (1052)
 *   W5  tranche A at a pool price != 1: a deposit whose price-guard term `(r % ss) * 10000 / ss` is fractional at the bound (1719)
 *   W6  tranche A: tokens sent to the staging account before an exit stay there (1527)
 *   W7  tranche A [books]: a re-seed when only the dead shares are left at value 0 (1783)
 *   W8  market B, real Core bad debt (two liquidations as main L1 / L2): a senior deficit, the junior refilled to its claim, then a gain
 *       smaller than the deficit (1012); an exit of 1 atom that IM pays 0 for (1528, and 1460 on that path); every real staker leaves
 *       while the deficit is open, then a newcomer deposits (1784)
 * Rows marked [forged] run on bytes written with surfnet_setAccount and restored after the row. In W3 the states of M545, M548, M563 and M566
 * (another owner or another marketId at the pinned address) can also come from a market that is closed and its address used again; the state
 * of M544 (a pool without shares while the receipt holds some) comes from no instruction. The W3 comment below gives the reason for each; [books] marks a ledger state that real activity reaches but this suite does not build (said in the row). Every other row runs on
 * real cluster state; the only cheatcodes are the mock Pyth feed and pausing the clock.
 * Env: as btranche-findings11-e2e.ts (BT_ABI=7, run by e2e-btranche.sh with TEST=btranche-findings13-e2e.ts); F13_ONLY (comma list of
 * families: debugging only, later families need the earlier ones' state).
 */
import fs from "node:fs";
import { Connection, Keypair, PublicKey, SystemProgram, Transaction, TransactionInstruction, VersionedTransaction, sendAndConfirmTransaction } from "@solana/web3.js";
import { createAccount as createTokAccount, createMint, mintTo, transfer as tokTransfer } from "@solana/spl-token";
import { deriveDexVault, deriveOracleAuth, adapterInit, adapterCrank, depositBuffer, initPortfolio, depositCollateral, trade, liquidate } from "../../work/percolator-cli-local/src/lean/instructions.js";
import { deriveInsPool, insInitPool, MODULE_INS_RECEIPT_SIZE, InsPoolOff, InsRecOff } from "../../work/percolator-cli-local/src/lean/insurance-module.js";
import { MARKET_SIZE, ADAPTER_CFG_SIZE, MktOff, PORTFOLIO_SIZE, TRADE_MODE } from "../../work/percolator-cli-local/src/lean/constants.js";
import { parseMarket } from "../../work/percolator-cli-local/src/lean/parsers.js";
import { PYTH_FEED_IDS } from "../../work/percolator-cli-local/src/lean/pyth.js";
import { MOCK_PYTH, mockPythBytes, localSetFeed, clusterClock } from "../../work/percolator-cli-local/scripts/_r9-liq9-mock.js";
import { MARKET_RECORD_SIZE, deriveSplitPda, launchMarket, LaunchParams } from "../client/launcher.js";
import { pushFeedOf, initLauncherV7, activateV7, V7_MAX_STALENESS, V7_MAX_FEED_AGE, V7_MAX_CONF_BPS } from "./btranche-world.js";
import {
  BERR, deriveTranchePda, derivePinsPda, programDataOf, initTranche, trancheVerifyAccounts, depositSenior, depositJunior, sync,
  requestExit, cancelExit, completeExit, completeExitUnsafe, juniorWithdraw, initPins, settle, hasRealSenior, type TrEnv, type TrParams, type Led,
} from "../client/btranche.js";

const ABI = Number(process.env.BT_ABI ?? "7");
const RPC = process.env.SOLANA_RPC_URL!; const conn = new Connection(RPC, "confirmed");
const mani = JSON.parse(fs.readFileSync(process.env.V2_MANIFEST!, "utf8"));
const P = new PublicKey(mani.percolator), DEX = new PublicKey(mani.dex), MINT = new PublicKey(mani.usdc);
const LP = new PublicKey(process.env.LAUNCHER_ID!), BT = new PublicKey(process.env.BTRANCHE_ID!);
const IM = new PublicKey(mani.insuranceModule), OA = new PublicKey(mani.oracleAdapter), PVP = new PublicKey(mani.percolatorVault);
const TOLY_BTC_ADP = new PublicKey(mani.markets.BTC.adapterCfg);
const TOKEN_PROGRAM = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA"), SYSTEM = SystemProgram.programId;
const LOADER_UP = new PublicKey("BPFLoaderUpgradeab1e11111111111111111111111");
const [VAULT] = deriveDexVault(P, DEX);
const VA = { dex: DEX, mint: MINT, vault: VAULT };
const funder = Keypair.fromSecretKey(Uint8Array.from(JSON.parse(fs.readFileSync(`${process.env.HOME}/.config/solana/id.json`, "utf8"))));
const FEED_ID = Buffer.from(PYTH_FEED_IDS.BTC, "hex");
const PERR = { aliasedAccounts: 109, invalidTokenProg: 120 } as const;
const C = (n: number) => `Custom:${n}`;
const NOWHERE = Keypair.generate().publicKey;
/** Companions/BufferTranche.lean PINS_RENT */
const PINS_RENT = 1_614_720;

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
const tokFor = (owner: PublicKey, mint = MINT) => createTokAccount(conn, funder, mint, owner, Keypair.generate(), { commitment: "confirmed" });
const sleep = (ms: number) => new Promise((r) => setTimeout(r, ms));
const slotNow = async () => BigInt(await conn.getSlot("confirmed"));
async function waitSlot(target: bigint) { while ((await slotNow()) < target) await sleep(200); }
async function rpc(method: string, params: any[]) {
  const r = await fetch(RPC, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
  const j: any = await r.json(); if (j.error) throw new Error(`${method}: ${JSON.stringify(j.error)}`); return j.result;
}
const setAcct = (key: PublicKey, owner: PublicKey, data: Buffer, lamports = 50_000_000) =>
  rpc("surfnet_setAccount", [key.toBase58(), { lamports, data: data.toString("hex"), owner: owner.toBase58(), executable: false }]);
const withU64 = (b: Buffer, off: number, v: bigint) => { const c = Buffer.from(b); c.writeBigUInt64LE(v, off); return c; };
const rnd = () => Keypair.generate().publicKey;
const tokBytes = (mint: PublicKey, owner: PublicKey, amount = 0n) => { const b = Buffer.alloc(165); mint.toBuffer().copy(b, 0); owner.toBuffer().copy(b, 32); b.writeBigUInt64LE(amount, 64); b[108] = 1; return b; };
const cloneIx = (ix: TransactionInstruction) => new TransactionInstruction({ programId: ix.programId, data: Buffer.from(ix.data), keys: ix.keys.map((k) => ({ ...k })) });
const setKey = (ix: TransactionInstruction, i: number, pubkey: PublicKey) => { const c = cloneIx(ix); c.keys[i] = { ...c.keys[i], pubkey }; return c; };
const U = (a: bigint) => `${a < 0n ? "-" : ""}${(a < 0n ? -a : a) / 1_000_000n}.${((a < 0n ? -a : a) % 1_000_000n).toString().padStart(6, "0")}`;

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

// ------------------------------------------------------------------ simulation (as findings11)
type Sim = { err: string | null; accts: (Buffer | null)[] };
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
const ONLY = (process.env.F13_ONLY ?? "").split(",").filter(Boolean);
const fam = (id: string) => id.split(".")[0];
const show = (x: string | null) => (x === null ? "LANDS" : x);
const asList = (x: TransactionInstruction | TransactionInstruction[]) => (Array.isArray(x) ? x : [x]);
/** a refusal / landing row: want exactly `want` (null = lands). `mut`: the manifest ids the row is aimed at (documentation only). */
async function row(id: string, mut: string, what: string, ix: TransactionInstruction | TransactionInstruction[], signers: Keypair[], want: string | null) {
  let got: string | null; try { got = (await simX(asList(ix), signers)).err; } catch (e: any) { got = `THROW ${`${e?.message ?? e}`.slice(0, 160)}`; }
  check(id, got === want, `${what}${mut ? ` {${mut}}` : ""}: ${show(got)} (want ${show(want)})`);
}
/** a state row: the simulation must land, then every named check on the post-simulation bytes of `read` must hold (one printed row each) */
type SCheck = [name: string, mut: string, f: (a: Buffer[]) => [boolean, string]];
async function srow(id: string, what: string, ix: TransactionInstruction | TransactionInstruction[], signers: Keypair[], read: PublicKey[], checks: SCheck[]) {
  let s: Sim; try { s = await simX(asList(ix), signers, read); } catch (e: any) { s = { err: `THROW ${`${e?.message ?? e}`.slice(0, 160)}`, accts: [] }; }
  for (const [name, mut, f] of checks) {
    if (s.err !== null || s.accts.length !== read.length || s.accts.some((a) => !a)) { check(`${id}.${name}`, false, `${what} {${mut}}: ${show(s.err)}${s.err === null ? " (no account data returned)" : ""} (want LANDS)`); continue; }
    const [ok, d] = f(s.accts as Buffer[]); check(`${id}.${name}`, ok, `${what} {${mut}}: ${d}`);
  }
}
async function guard(name: string, fn: () => Promise<void>) { if (ONLY.length && !ONLY.includes(name)) return; try { await fn(); } catch (e: any) { check(`${name}.fatal`, false, `${e?.message ?? e} ${(e?.logs ?? []).slice(-3).join(" | ")}`); } }

// ------------------------------------------------------------------ market builder (as findings11)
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

// ------------------------------------------------------------------ layouts (Companions/BufferTranche.lean CfgOff / RecOff) and the books
const CFG_SIZE = 480, REC_SIZE = 104, IMREC_SIZE = MODULE_INS_RECEIPT_SIZE;
const CO = { gainBps: 360, sv: 400, claim: 408, jv: 416, ss: 424, jPending: 432, jUnlock: 440, lastSync: 448, jclaim: 464 } as const;
const RO = { shares: 72, pending: 80, unlock: 88, capVal: 96 } as const;
const u64 = (b: Buffer, o: number) => b.readBigUInt64LE(o);
type CfgSet = Partial<Record<keyof typeof CO, bigint>>;
const cfgWith = (s: CfgSet) => (b: Buffer) => { let c = Buffer.from(b); for (const [k, v] of Object.entries(s)) c = withU64(c, CO[k as keyof typeof CO], v as bigint); return c; };
const ledOf = (c: Buffer): Led => ({ sv: u64(c, CO.sv), claim: u64(c, CO.claim), jv: u64(c, CO.jv), jclaim: u64(c, CO.jclaim) });
const showL = (l: Led) => `sv ${U(l.sv)} claim ${U(l.claim)} jv ${U(l.jv)} jclaim ${U(l.jclaim)}`;
const navOf = (R: bigint, B: bigint, T: bigint) => (T === 0n || R === 0n ? 0n : (R * B) / T);
/** the tranche's books and its IM position (R receipt shares, T pool shares, B Market.buffer, V = floor(R * B / T)) */
async function booksOf(e: TrEnv) {
  const c = await acct(e.cfg), r = await acct(e.imReceipt), p = await acct(e.pool), m = await acct(e.market);
  const R = u64(r, InsRecOff.shares), T = u64(p, InsPoolOff.totalShares), B = u64(m, MktOff.buffer);
  return { c, led: ledOf(c), ss: u64(c, CO.ss), jPending: u64(c, CO.jPending), R, T, B, V: navOf(R, B, T) };
}
type Books = Awaited<ReturnType<typeof booksOf>>;
/** the credit DepositSenior / DepositJunior measure for `a` atoms (depositIm: V1 - V0; IM kind 1 mints floor(a * T / B), IM:563) */
const creditOf = (b: Books, a: bigint) => { const s = (a * b.T) / b.B; return s === 0n ? 0n : navOf(b.R + s, b.B + a, b.T + s) - b.V; };
/** requirePriceGuard (1715-1720) with the head's ceiling and with the floor of M690, for a non-reseed deposit of credit `c` */
function guardOf(b: Books, c: bigint) {
  const ss = b.ss, sv = b.led.sv, m = (c * ss) / sv, r = c * ss - m * sv, qa = r / ss;
  if (m === 0n || qa > c / 10_000n) return null;
  const num = (r % ss) * 10_000n, bound = c - qa * 10_000n;
  return { m, r, qa, bound, tCeil: (num + ss - 1n) / ss, tFloor: num / ss };
}
const tokAmt = (b: Buffer) => u64(b, 64);
type Hit = { a: bigint; c: bigint; g: NonNullable<ReturnType<typeof guardOf>> };
/** the cushion limit of tranche A (juniorMinBps 3000): floor(juniorKept * 10000 / 3000) */
const capOfA = (b: Books) => (b.led.jv - (b.jPending < b.led.jv ? b.jPending : b.led.jv)) * 10_000n / 3000n;
/** deposit amounts at books `b`: `hit` = the head's ceiling refuses and a floor would pass (floor(t) <= c - qa * 10000 < ceil(t)); `pass` = both pass with
 *  a fractional t. With a class price p = sv / ss, r < sv gives qa <= floor(p) and t < 10000, so a boundary needs a credit below ~10000 * (floor(p) + 1). */
function guardAmounts(b: Books, aMax = 40_000n) {
  let hit: Hit | null = null, pass: Hit | null = null;
  for (let a = 1n; a <= aMax && !(hit && pass); a++) {
    const c = creditOf(b, a); if (c <= 0n || b.led.sv + c > capOfA(b)) continue;
    const g = guardOf(b, c); if (!g) continue;
    if (!hit && g.tCeil > g.bound && g.tFloor <= g.bound) hit = { a, c, g };
    if (!pass && g.tCeil <= g.bound && g.tCeil > g.tFloor) pass = { a, c, g };
  }
  return hit && pass ? { hit, pass } : null;
}

/** tranche A and the W1 InitTranche kit: no parameter at an Init bound (W1 sets one bound per row) */
const PARAMS_A: TrParams = { seniorGainBps: 8000n, juniorMinBps: 3000n, exitDelay: 40n, exitMode: 0n, minDeposit: 1n, exitWindow: 10n };
const PARAMS_B: TrParams = { seniorGainBps: 8000n, juniorMinBps: 2000n, exitDelay: 40n, exitMode: 0n, minDeposit: 1n, exitWindow: 10n };
const G_BPS = 8000n;

/** wait for a ticket's unlock, pause the clock inside [unlock, unlock + W] (the slot a simulation sees: a simulated Sync's lastSync stamp),
 *  run `fn`, resume the clock */
async function atWindow(probe: TrEnv, unlock: bigint, W: bigint, fn: (now: bigint) => Promise<void>) {
  await waitSlot(unlock);
  for (let i = 0; i < 8; i++) {
    await rpc("surfnet_pauseClock", []);
    let resumed = false;
    try {
      const s = await simX([sync(probe)], [], [probe.cfg]);
      if (s.err || !s.accts[0]) throw new Error(`slot probe refused: ${s.err}`);
      const now = u64(s.accts[0], CO.lastSync);
      if (now > unlock + W) throw new Error(`paused at ${now}, past the ticket window ${unlock}..${unlock + W}`);
      if (now >= unlock) { await fn(now); return; }
      await rpc("surfnet_resumeClock", []); resumed = true; await sleep(500);
    } finally { if (!resumed) await rpc("surfnet_resumeClock", []); }
  }
  throw new Error(`the simulated slot did not reach ${unlock}`);
}

async function main() {
  console.log(`btranche FINDINGS-13 e2e (ABI ${ABI}): RPC ${RPC} tranche ${BT.toBase58()}`);
  FEED_TYPE = (await acct(TOLY_BTC_ADP))[5];
  const creator = Keypair.generate(), alice = Keypair.generate(), bob = Keypair.generate(), erin = Keypair.generate(), donor = Keypair.generate();
  const carol = Keypair.generate(), dave = Keypair.generate(), frank = Keypair.generate(), liqr = Keypair.generate();
  const people = { creator, alice, bob, erin, donor, carol, dave, frank, liqr };
  await sendRaw(Object.values(people).map((k) => SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: k.publicKey, lamports: 50_000_000 })), []);
  const tok: Record<string, PublicKey> = {};
  for (const [n, k] of Object.entries(people)) { tok[n] = await tokFor(k.publicKey); await mintTo(conn, funder, MINT, tok[n], funder, 2_000_000_000n, [], { commitment: "confirmed" }); }
  const tokOf = (k: Keypair) => tok[Object.entries(people).find(([, v]) => v === k)![0]];
  const [PINS] = derivePinsPda(BT);

  // ================= W0 InitPins (2198 `curLam < PINS_RENT`). At curLam == PINS_RENT the head transfers nothing; `<=` sends a 0-lamport
  // system transfer from the authority, which the system program refuses when the authority's account carries data ("from must not carry
  // data", tested before the amount). Real state: the upgrade authority is moved (loader SetAuthorityChecked) to a system-owned account that
  // holds 8 bytes, and anyone sends exactly PINS_RENT lamports to the pins address first. The InitPins then lands for real (this session's pins).
  await guard("W0", async () => {
    const X = Keypair.generate(), pd = programDataOf(BT);
    await sendRaw([SystemProgram.createAccount({ fromPubkey: funder.publicKey, newAccountPubkey: X.publicKey, lamports: await rentFor(8), space: 8, programId: SYSTEM })], [X]);
    await sendRaw([new TransactionInstruction({ programId: LOADER_UP, data: Buffer.from([7, 0, 0, 0]), keys: [
      { pubkey: pd, isSigner: false, isWritable: true }, { pubkey: funder.publicKey, isSigner: true, isWritable: false }, { pubkey: X.publicKey, isSigner: true, isWritable: false }] })], [X]);
    await sendRaw([SystemProgram.transfer({ fromPubkey: funder.publicKey, toPubkey: PINS, lamports: PINS_RENT })], []);
    const pdB = await acct(pd), xa = await info(X.publicKey), pa = await info(PINS);
    const authX = pdB[12] === 1 && new PublicKey(pdB.subarray(13, 45)).equals(X.publicKey);
    if (!authX || xa.data.length !== 8 || !xa.owner.equals(SYSTEM) || pa.lamports !== PINS_RENT || pa.data.length !== 0)
      throw new Error(`W0 setup: authority moved ${authX}, X data ${xa.data.length}, pins ${pa.lamports} lamports / ${pa.data.length} B`);
    const ix = initPins(BT, { authority: X.publicKey, percProg: P, imProg: IM, launcherProg: LP });
    await row("W0.pins-prefunded-exact", "M673", `pins PDA holds exactly PINS_RENT ${PINS_RENT}, upgrade authority = a system account with 8 data bytes: InitPins`, ix, [X], null);
    await sendRaw([ix], [X]);
    const pb = await info(PINS);
    check("W0.pins-created", pb.owner.equals(BT) && pb.lamports === PINS_RENT && pb.data.length === 104, `pins owned by the program, ${pb.lamports} lamports (no top-up), ${pb.data.length} B`);
  });

  // ================= market A, tranche A (juniorMinBps 3000, exitDelay 40, exitWindow 10, minDeposit 1)
  await writeFeed(PRICE0);
  const lcfg = await launcherCfg();
  const LA = await launch(lcfg, creator);
  const verifyA = await trancheVerifyAccounts(conn, LA.rec);
  const initArgs = { prog: BT, percProg: P, imProg: IM, pool: LA.pool, market: LA.mkt, dex: DEX, mint: MINT, launcherProg: LP, record: LA.rec, juniorOwner: creator.publicKey, tokenProgram: TOKEN_PROGRAM, params: PARAMS_A, verify: verifyA };

  // ================= W1 InitTranche (Op 0) on market A: a fresh cfg / IM receipt / staging per row (as findings11 Y1)
  // keys: 0 cfg 1 percProg 2 imProg 3 pool 4 mkt 5 dex 6 mint 7 lProg 8 mrec 9 jOwner 10 staging 11 imRec 12 tranchePda 13 tokProg 14 pins 15 lcfg 16 oc 17 f0 [18 f1]
  await guard("W1", async () => {
    await writeFeed(PRICE0);
    if (verifyA.legs.length !== 1) throw new Error(`market A oracle cfg has ${verifyA.legs.length} legs (want 1)`);
    const kit = async (o: { params?: Partial<TrParams>; legs?: PublicKey[] } = {}) => {
      const cfgK = Keypair.generate(), imK = Keypair.generate(), stg = rnd(); const [pda] = deriveTranchePda(BT, cfgK.publicKey);
      await setAcct(cfgK.publicKey, BT, Buffer.alloc(CFG_SIZE)); await setAcct(imK.publicKey, IM, Buffer.alloc(IMREC_SIZE)); await setAcct(stg, TOKEN_PROGRAM, tokBytes(MINT, pda));
      const ix = initTranche({ ...initArgs, params: { ...PARAMS_A, ...(o.params ?? {}) }, verify: o.legs ? { ...verifyA, legs: o.legs } : verifyA, cfg: cfgK.publicKey, staging: stg, imReceipt: imK.publicKey });
      return { ix, s: [cfgK, imK, creator] };
    };
    let k = await kit(); await row("W1.baseline", "", "a valid InitTranche (18 accounts; juniorMinBps 3000, exitDelay 40, exitWindow 10: no bound at equality)", k.ix, k.s, null);
    // 1546: the lower bounds are inclusive (main B0 refuses 999 / 19 / 0; f11 Y1 tests the upper bounds only)
    k = await kit({ params: { juniorMinBps: 1000n } }); await row("W1.min-bps-1000", "M629", "juniorMinBps = MIN_JUNIOR_BPS 1000", k.ix, k.s, null);
    k = await kit({ params: { exitDelay: 20n, exitWindow: 5n } }); await row("W1.delay-20", "M630", "exitDelay = MIN_EXIT_DELAY 20 (exitWindow 5 = 20 / 4)", k.ix, k.s, null);
    k = await kit({ params: { exitDelay: 100n, exitWindow: 1n } }); await row("W1.window-1", "M631", "exitWindow = 1 (exitDelay 100)", k.ix, k.s, null);
    // 1583 / 1589: with 19 accounts the 19th is the f1 cursor and must not be a duplicate (one-leg oracle cfg: verifiedNow does not read f1).
    // 1583 `!(n >= 19)` / `n > 19` make f1 = f0 (not a duplicate); 1589 `!(n >= 19)` / `n > 19` skip the test: the duplicate lands.
    k = await kit({ legs: [verifyA.legs[0], rnd()] }); await row("W1.19-accounts-one-leg", "", "19 accounts, the 19th a fresh key (one-leg oracle cfg)", k.ix, k.s, null);
    k = await kit({ legs: [verifyA.legs[0], verifyA.legs[0]] });
    await row("W1.19th-duplicates-18th", "M531 M532 M641 M642", "19 accounts, the 19th = the 18th (the oracle leg) again", k.ix, k.s, C(PERR.aliasedAccounts));
    // 1649: the token program slot = the system program (staging is a real Token account: without the test the init stops at 1650 badStaging)
    k = await kit(); await row("W1.token-prog-system", "M469", "tokProg = the system program", setKey(k.ix, 13, SYSTEM), k.s, C(PERR.invalidTokenProg));
  });

  const trA = await newProgAcct(BT, CFG_SIZE); const [PDA_A] = deriveTranchePda(BT, trA.kp.publicKey);
  const stagingA = await tokFor(PDA_A), imRecA = await newProgAcct(IM, IMREC_SIZE);
  await sendRaw([trA.ix, imRecA.ix, initTranche({ ...initArgs, cfg: trA.kp.publicKey, staging: stagingA, imReceipt: imRecA.kp.publicKey })], [trA.kp, imRecA.kp, creator]);
  const envA: TrEnv = { prog: BT, cfg: trA.kp.publicKey, staging: stagingA, imReceipt: imRecA.kp.publicKey, pool: LA.pool, dex: DEX, market: LA.mkt, mint: MINT, dexVault: VAULT, tokenProgram: TOKEN_PROGRAM, imProg: IM, percProg: P };
  // junior 30.001001 USDC: IM's first deposit keeps 1000 dead shares, so jv = 30000001 (not a multiple of 3: jv * 10000 / 3000 is not whole)
  await sendRaw([depositJunior(envA, { owner: creator.publicKey, sourceToken: tok.creator, amount: 30_001_001n, imReceiptSigner: true })], [creator, imRecA.kp]);
  /** a senior deposit into a fresh receipt (created in the same transaction) */
  const depFresh = async (e: TrEnv, who: Keypair, amount: bigint) => {
    const r = await newProgAcct(BT, REC_SIZE);
    return { ixs: [r.ix, depositSenior(e, { receipt: r.kp.publicKey, freshReceipt: true, owner: who.publicKey, sourceToken: tokOf(who), amount, minShares: 0n, minJunior: 0n })], s: [who, r.kp], rec: r.kp.publicKey };
  };

  // ================= W2 the cushion on the first senior deposit (1142) and the token program of DepositSenior (1460)
  let RA_A: PublicKey | null = null;
  await guard("W2", async () => {
    const b = await booksOf(envA);
    if (b.B !== b.T || b.V !== b.led.jv || b.ss !== 0n) throw new Error(`tranche A not at pool price 1 / junior only: B ${b.B} T ${b.T} V ${b.V} jv ${b.led.jv}`);
    const jv = b.led.jv, lim = (jv * 10_000n) / 3000n;
    if ((jv * 10_000n) % 3000n === 0n) throw new Error(`jv ${jv}: jv * 10000 / 3000 is whole`);
    // at pool price 1 the credit is the amount (IM mints a * T / B = a shares, V1 - V0 = a): a re-seed with sv' = credit
    if (creditOf(b, lim + 1n) !== lim + 1n) throw new Error("credit != amount at pool price 1");
    let d = await depFresh(envA, alice, lim);
    await row("W2.cushion-at-floor", "", `first senior deposit of floor(jv * 10000 / 3000) = ${lim} (jv ${jv})`, d.ixs, d.s, null);
    d = await depFresh(envA, alice, lim + 1n);
    await row("W2.cushion-floor-plus-1", "M679", `first senior deposit of ${lim + 1n} = ceil(jv * 10000 / 3000) (jv * 10000 / 3000 = ${lim}.${((jv * 10_000n) % 3000n * 100n) / 3000n})`, d.ixs, d.s, C(BERR.ratioBreached));
    d = await depFresh({ ...envA, tokenProgram: SYSTEM }, alice, 1_000_000n);
    await row("W2.deposit-token-prog-system", "M468", "a senior deposit with the token program slot = the system program", d.ixs, d.s, C(PERR.invalidTokenProg));
    d = await depFresh(envA, alice, 60_000_000n);
    await sendRaw(d.ixs, d.s); RA_A = d.rec;
  });

  // ================= W3 [forged] liveness reads of the pinned pool / market (956, 961, 963 in liveNav; 1129, 1131 in marketGate)
  // The bytes are written with surfnet_setAccount and restored after each row. Reachability (second reviewer, review-new/REVIEW.md): an IM pool with 0 shares
  // while a receipt holds some (M544) cannot happen (IM moves pool and receipt shares together, no pool close); a pinned Core market with another owner or marketId
  // (M545 M548 M563 M566) CAN: Core closes a RESOLVED market with buffer 0 and anyone can re-create the account at the same key (launcher-findings12 case I2). NAV 0 on Sync = the books take a total loss (sv = jv = 0).
  await guard("W3", async () => {
    const b = await booksOf(envA);
    if (b.V !== b.led.sv + b.led.jv || b.led.sv === 0n) throw new Error(`tranche A books ${showL(b.led)} != NAV ${b.V}`);
    const zero = (mut: string): SCheck => ["nav-0", mut, ([c]) => { const l = ledOf(c); return [l.sv === 0n && l.jv === 0n, `${showL(l)} (want sv 0 and jv 0: the NAV read as 0; was ${showL(b.led)})`]; }];
    const mktOwner: Patch = { key: envA.market, f: (x) => x, owner: NOWHERE };
    const mktId: Patch = { key: envA.market, f: (x) => withU64(x, MktOff.marketId, u64(x, MktOff.marketId) + 1n) };
    await withPatch([{ key: envA.pool, f: (x) => withU64(x, InsPoolOff.totalShares, 0n) }], () =>
      srow("W3.nav-pool-zero-shares", "[forged] IM pool totalShares 0 while the tranche's receipt holds shares: Sync", sync(envA), [], [envA.cfg], [zero("M544")]));
    await withPatch([mktOwner], () => srow("W3.nav-market-foreign-owner", "[forged] the pinned market's bytes owned by another program: Sync", sync(envA), [], [envA.cfg], [zero("M545")]));
    await withPatch([mktId], () => srow("W3.nav-market-other-id", "[forged] the pinned market's marketId + 1: Sync", sync(envA), [], [envA.cfg], [zero("M548")]));
    // the gate: FLAT (live, no position) needs a notice; FINAL does not, and then the Sync of the withdrawal reads NAV 0, so 1 USDC > jv 0
    const jw = await juniorWithdraw(conn, envA, { owner: creator.publicKey, destToken: tok.creator, amount: 1_000_000n });
    await row("W3.gate-flat-needs-notice", "", "creator withdraws 1 USDC with no notice on the live flat market A", jw, [creator], C(BERR.noticeRequired));
    await withPatch([mktOwner], () => row("W3.gate-market-foreign-owner", "M563", "[forged] market owned by another program: FINAL (no notice), NAV 0, 1 USDC > jv", jw, [creator], C(BERR.insufficient)));
    await withPatch([mktId], () => row("W3.gate-market-other-id", "M566", "[forged] market marketId + 1: FINAL (no notice), NAV 0, 1 USDC > jv", jw, [creator], C(BERR.insufficient)));
  });

  // ================= W4 the senior part of a gain is rounded DOWN (1052 mulDiv64): a donation whose NAV gain g has g * 8000 % 10000 != 0
  await guard("W4", async () => {
    const b = await booksOf(envA);
    if (b.V !== b.led.sv + b.led.jv || b.led.claim !== b.led.sv || b.led.jclaim !== b.led.jv || b.ss <= 1000n) throw new Error(`tranche A books ${showL(b.led)} NAV ${b.V}`);
    // the donation D: its senior part is not whole (this row), and the books after the split admit a price-guard boundary deposit (W5)
    let D = 1_000_000n, g = 0n;
    for (;; D++) {
      g = navOf(b.R, b.B + D, b.T) - b.V; if (g <= 0n || (g * G_BPS) % 10_000n === 0n) continue;
      const sg = (g * G_BPS) / 10_000n;
      const after: Books = { ...b, B: b.B + D, V: b.V + g, led: { sv: b.led.sv + sg, claim: b.led.claim + sg, jv: b.led.jv + g - sg, jclaim: b.led.jclaim + g - sg } };
      if (guardAmounts(after)) break;
      if (D > 1_200_000n) throw new Error("no donation size gives a price-guard boundary");
    }
    await sendRaw([depositBuffer(P, VA, { market: envA.market, depositor: donor.publicKey, sourceToken: tok.donor, amount: D })], [donor]);
    const b1 = await booksOf(envA);
    if (b1.V - b.V !== g) throw new Error(`NAV gain ${b1.V - b.V} != model ${g}`);
    const exp = settle(true, G_BPS, b.led, b1.V), sgF = (g * G_BPS) / 10_000n;
    if (exp.sv !== b.led.sv + sgF) throw new Error("model");
    await srow("W4.gain-split-floor", `donation ${U(D)} (permissionless Core DepositBuffer): NAV gain ${g} atoms, senior part ${g} * 8000 / 10000 = ${sgF}.${((g * G_BPS) % 10_000n) / 1000n}: Sync`,
      sync(envA), [], [envA.cfg], [
        ["sv", "M678", ([c]) => [ledOf(c).sv === exp.sv, `sv ${ledOf(c).sv} (want ${exp.sv} = ${b.led.sv} + ${sgF}, rounded down)`]],
        ["jv", "M678", ([c]) => [ledOf(c).jv === exp.jv && ledOf(c).claim === exp.claim, `jv ${ledOf(c).jv} claim ${ledOf(c).claim} (want ${exp.jv} / ${exp.claim})`]]]);
    await sendRaw([sync(envA)], []);
  });

  // ================= W5 the price guard's second step rounds its term UP (1719 mulDiv64Ceil): at a pool price != 1 (after W4) a deposit whose
  // credit c gives `floor(t) <= c - qa * 10000 < ceil(t)`, t = (r % ss) * 10000 / ss. The credit is the program's own measurement (V1 - V0,
  // IM minting floor(a * T / B)), checked on chain by simulating a junior deposit of the same amount.
  await guard("W5", async () => {
    const b = await booksOf(envA);
    if (b.V !== b.led.sv + b.led.jv || b.B === b.T || b.led.claim !== b.led.sv) throw new Error(`tranche A books ${showL(b.led)} NAV ${b.V} B ${b.B} T ${b.T}`);
    const ga = guardAmounts(b); if (!ga) throw new Error("no boundary amount at these books");
    const { hit, pass } = ga;
    for (const h of [hit, pass]) {
      const s = await simX([depositJunior(envA, { owner: creator.publicKey, sourceToken: tok.creator, amount: h.a })], [creator], [envA.cfg]);
      if (s.err || !s.accts[0] || ledOf(s.accts[0]).jv - b.led.jv !== h.c) throw new Error(`credit of ${h.a}: ${s.err ?? ledOf(s.accts[0]!).jv - b.led.jv} != model ${h.c}`);
    }
    const desc = (h: Hit) => `deposit ${h.a} atoms, credit ${h.c} (ss ${b.ss}, sv ${b.led.sv}): r ${h.g.r}, qa ${h.g.qa}, t = ${h.g.tFloor}..${h.g.tCeil} vs c - qa * 10000 = ${h.g.bound}`;
    let d = await depFresh(envA, bob, pass.a);
    await row("W5.guard-ceil-within", "", desc(pass), d.ixs, d.s, null);
    d = await depFresh(envA, bob, hit.a);
    await row("W5.guard-ceil-over", "M690", desc(hit), d.ixs, d.s, C(BERR.priceGuard));
  });

  // ================= W6 an exit pays what IM paid, measured as the staging balance AFTER - BEFORE (1527): tokens anyone sent to the staging
  // account earlier stay there (SPL Transfer to the staging token account is permissionless)
  await guard("W6", async () => {
    const b = await booksOf(envA);
    let a = 10_000_000n; for (;; a++) { const c = creditOf(b, a), g = c > 0n ? guardOf(b, c) : null; if (g && g.tCeil <= g.bound && b.led.sv + c <= capOfA(b)) break; }
    const d = await depFresh(envA, bob, a); await sendRaw(d.ixs, d.s);
    const RB = d.rec, x = u64(await acct(RB), RO.shares) / 2n;
    await sendRaw([requestExit(envA, { receipt: RB, owner: bob.publicKey, shares: x })], [bob]);
    const tk = await acct(RB), unlock = u64(tk, RO.unlock), cap = u64(tk, RO.capVal);
    await tokTransfer(conn, funder, tok.donor, stagingA, donor, 7n, [], { commitment: "confirmed" });
    if (tokAmt(await acct(stagingA)) !== 7n) throw new Error("staging balance != 7");
    await atWindow(envA, unlock, PARAMS_A.exitWindow, async (now) => {
      const s = await booksOf(envA), st = settle(hasRealSenior(s.ss), G_BPS, s.led, s.V);
      const live = (x * st.sv) / s.ss, out = live < cap ? live : cap, ims = (out * s.T) / s.B, paid = (ims * s.B) / s.T;
      const bob0 = tokAmt(await acct(tok.bob));
      await srow("W6.staging-donation", `7 atoms sent to the staging account; bob completes ${x} shares at slot ${now} (out ${out}, IM burns ${ims} shares, pays ${paid})`,
        await completeExit(conn, envA, { receipt: RB, owner: bob.publicKey, destToken: tok.bob }), [bob], [tok.bob, stagingA], [
          ["payout", "M687", ([t]) => [paid > 0n && tokAmt(t) - bob0 === paid, `bob +${tokAmt(t) - bob0} (want IM's payout ${paid}, without the 7 donated atoms)`]],
          ["staging-kept", "M687", ([, sg]) => [tokAmt(sg) === 7n, `staging ${tokAmt(sg)} after the exit (want 7)`]]]);
    });
  });

  // ================= W7 [books] the re-seed when only the dead shares are left at value 0 (1783 `ss <= DEAD_SHARES`, at equality). Real path:
  // a loss that takes the tranche NAV to 0 while the market stays ACTIVE with a positive buffer (IM refuses deposits otherwise), then every real
  // staker exits at 0 (a ~100% Market.buffer charge; not built here). The books are set consistent with the live NAV: sv 0, claim 0, jv = NAV.
  await guard("W7", async () => {
    const b = await booksOf(envA);
    await withPatch([{ key: envA.cfg, f: cfgWith({ ss: 1000n, sv: 0n, claim: 0n, jv: b.V, jclaim: b.V, jPending: 0n, jUnlock: 0n }) }], async () => {
      const d = await depFresh(envA, erin, 2_000_000n);
      await row("W7.reseed-dead-shares-at-0", "M653", "[books] seniorShares 1000 (the dead shares), sv 0, claim 0, jv = NAV: erin deposits 2 USDC (a re-seed)", d.ixs, d.s, null);
    });
  });

  // ================= market B, tranche B: real Core bad debt (main L1 / L2: two shorts, liquidated at 111 and 118)
  let envB: TrEnv | null = null; let RA_B: PublicKey | null = null, RB_B: PublicKey | null = null;
  await guard("W8", async () => {
    const LB = await launch(lcfg, creator);
    const trB = await newProgAcct(BT, CFG_SIZE); const [PDA_B] = deriveTranchePda(BT, trB.kp.publicKey);
    const stagingB = await tokFor(PDA_B), imRecB = await newProgAcct(IM, IMREC_SIZE);
    await sendRaw([trB.ix, imRecB.ix, initTranche({ ...initArgs, params: PARAMS_B, pool: LB.pool, market: LB.mkt, record: LB.rec, verify: await trancheVerifyAccounts(conn, LB.rec),
      cfg: trB.kp.publicKey, staging: stagingB, imReceipt: imRecB.kp.publicKey })], [trB.kp, imRecB.kp, creator]);
    const e: TrEnv = { ...envA, cfg: trB.kp.publicKey, staging: stagingB, imReceipt: imRecB.kp.publicKey, pool: LB.pool, market: LB.mkt };
    envB = e;
    await sendRaw([depositJunior(e, { owner: creator.publicKey, sourceToken: tok.creator, amount: 40_000_000n, imReceiptSigner: true })], [creator, imRecB.kp]);
    let d = await depFresh(e, alice, 100_000_000n); await sendRaw(d.ixs, d.s); RA_B = d.rec;
    d = await depFresh(e, bob, 60_000_000n); await sendRaw(d.ixs, d.s); RB_B = d.rec;
    // trading (as main T): carol long 20 units against dave and frank short 10 each, $102 collateral per short
    const pC = await newProgAcct(P, PORTFOLIO_SIZE), pD = await newProgAcct(P, PORTFOLIO_SIZE), pF = await newProgAcct(P, PORTFOLIO_SIZE);
    await sendRaw([pC.ix, initPortfolio(P, { dex: DEX, portfolio: pC.kp.publicKey, owner: carol.publicKey }), pD.ix, initPortfolio(P, { dex: DEX, portfolio: pD.kp.publicKey, owner: dave.publicKey })], [pC.kp, carol, pD.kp, dave]);
    await sendRaw([pF.ix, initPortfolio(P, { dex: DEX, portfolio: pF.kp.publicKey, owner: frank.publicKey })], [pF.kp, frank]);
    await sendRaw([depositCollateral(P, VA, { portfolio: pC.kp.publicKey, depositor: carol.publicKey, sourceToken: tok.carol, amount: 900_000_000n }),
      depositCollateral(P, VA, { portfolio: pD.kp.publicKey, depositor: dave.publicKey, sourceToken: tok.dave, amount: 102_000_000n }),
      depositCollateral(P, VA, { portfolio: pF.kp.publicKey, depositor: frank.publicKey, sourceToken: tok.frank, amount: 102_000_000n })], [carol, dave, frank]);
    const QTY = 10_000_000n;
    await sendRaw([trade(P, { dex: DEX, market: LB.mkt, longPortfolio: pC.kp.publicKey, longOwner: carol.publicKey, shortPortfolio: pD.kp.publicKey, shortOwner: dave.publicKey, mode: TRADE_MODE.OPEN, qty: QTY })], [carol, dave]);
    await sendRaw([trade(P, { dex: DEX, market: LB.mkt, longPortfolio: pC.kp.publicKey, longOwner: carol.publicKey, shortPortfolio: pF.kp.publicKey, shortOwner: frank.publicKey, mode: TRADE_MODE.OPEN, qty: QTY })], [carol, frank]);
    const pushPrice = async (target: bigint) => {
      await writeFeed(target);
      for (let g = 0; g < 400; g++) {
        if (parseMarket(await acct(LB.mkt)).markPrice === target) return;
        try { await sendRaw([adapterCrank(OA, { cfg: LB.adp, market: LB.mkt, feed: PFEED, percolator: P })], []); } catch { await sleep(300); }
        if (g % 5 === 4) await writeFeed(target);
        await sleep(250);
      }
      throw new Error(`pushPrice: ${target} not reached`);
    };
    await pushPrice(111_000_000n);
    await sendRaw([liquidate(P, VA, { market: LB.mkt, portfolio: pD.kp.publicKey, liquidatorToken: tok.liqr, mode: 0 })], []); await sendRaw([sync(e)], []);
    await pushPrice(118_000_000n);
    await sendRaw([liquidate(P, VA, { market: LB.mkt, portfolio: pF.kp.publicKey, liquidatorToken: tok.liqr, mode: 0 })], []); await sendRaw([sync(e)], []);
    const b2 = await booksOf(e);
    check("W8.senior-deficit", b2.led.jv === 0n && b2.led.claim > b2.led.sv && b2.B < b2.T && b2.V === b2.led.sv,
      `after two Core bankruptcies: ${showL(b2.led)}, senior deficit ${U(b2.led.claim - b2.led.sv)}; pool price B/T = ${b2.B}/${b2.T} < 1`);
    // the creator refills the junior past its claim (junior deficit 0), then a gain smaller than the senior deficit arrives
    await sendRaw([depositJunior(e, { owner: creator.publicKey, sourceToken: tok.creator, amount: b2.led.jclaim + 5_000_000n })], [creator]);
    const b3 = await booksOf(e);
    if (b3.led.jclaim !== b3.led.jv || b3.led.claim <= b3.led.sv) throw new Error(`refill: ${showL(b3.led)}`);
    await sendRaw([depositBuffer(P, VA, { market: e.market, depositor: donor.publicKey, sourceToken: tok.donor, amount: 1_000_000n })], [donor]);
    const b4 = await booksOf(e), g = b4.V - (b4.led.sv + b4.led.jv), exp = settle(true, G_BPS, b4.led, b4.V);
    if (!(g >= 2n && g <= b4.led.claim - b4.led.sv && exp.sv === b4.led.sv + g)) throw new Error(`gain ${g} vs deficit ${b4.led.claim - b4.led.sv}`);
    // 1012 the senior deficit inside gainRemU: the whole gain restores it, nothing is split (sg = 0). Negated, the split part is computed
    // from the whole gain while gainSplitU restores the deficit: jclaim + (rem - sg) wraps below jclaim and 1055 refuses the Sync.
    await srow("W8.gain-below-deficit", `donation 1 USDC: NAV gain ${g} < senior deficit ${b4.led.claim - b4.led.sv}, junior deficit 0 (${showL(b4.led)}): Sync`, sync(e), [], [e.cfg], [
      ["books", "M477", ([c]) => { const l = ledOf(c); return [l.sv === exp.sv && l.claim === exp.claim && l.jv === exp.jv && l.jclaim === exp.jclaim, `${showL(l)} (want ${showL(exp)}: all ${g} to the senior deficit)`]; }]]);
    await sendRaw([sync(e)], []);
  });

  // ================= W9 an exit of 1 atom of value at pool price < 1: IM burns >= 1 share and pays 0 (IM:723 floor(burn * buffer / totalShares);
  // IM checks the token program only for a payout > 0, IM:737). With paid 0 the head makes no token transfer (1528) and refuses a wrong token program
  // up front (1460, checkIm).
  await guard("W9", async () => {
    if (!envB || !RB_B) throw new Error("no tranche B");
    const e: TrEnv = envB, RB: PublicKey = RB_B;
    const b = await booksOf(e);
    let x = 0n;
    for (let i = 1n; i < 1_000_000n; i++) {
      const live = (i * b.led.sv) / b.ss, cap = (i * b.led.claim) / b.ss, out = live < cap ? live : cap; if (out === 0n) continue;
      const ims = (out * b.T) / b.B; if (ims === 0n) continue;
      if ((ims * b.B) / b.T === 0n) { x = i; break; }
    }
    if (x === 0n) throw new Error(`no exit size with an IM payout of 0 (B ${b.B} T ${b.T})`);
    await sendRaw([requestExit(e, { receipt: RB, owner: bob.publicKey, shares: x })], [bob]);
    const tk = await acct(RB), unlock = u64(tk, RO.unlock), cap = u64(tk, RO.capVal);
    const mint2 = await createMint(conn, funder, funder.publicKey, null, 6, Keypair.generate(), { commitment: "confirmed" });
    const other = await tokFor(bob.publicKey, mint2);
    await atWindow(e, unlock, PARAMS_B.exitWindow, async (now) => {
      const s = await booksOf(e), st = settle(hasRealSenior(s.ss), G_BPS, s.led, s.V);
      const live = (x * st.sv) / s.ss, out = live < cap ? live : cap, ims = (out * s.T) / s.B, paid = (ims * s.B) / s.T;
      check("W9.exit-model", out >= 1n && ims >= 1n && paid === 0n, `slot ${now}: bob's ticket of ${x} shares is worth ${out} atom(s) (cap ${cap}); IM burns ${ims} share(s) at B/T ${s.B}/${s.T} and pays ${paid}`);
      let said = ""; try { await completeExit(conn, e, { receipt: RB, owner: bob.publicKey, destToken: tok.bob }); } catch (x: any) { said = `${x?.message ?? x}`; }
      check("W9.client-refuses", said.includes("the payout would be 0"), `the app client on this ticket: ${said || "built the instruction"}`);
      // the unguarded builder, on purpose: what the program does with it
      await row("W9.exit-pays-0", "", "bob completes it (destination: his own token account)", completeExitUnsafe(e, { receipt: RB, owner: bob.publicKey, destToken: tok.bob }), [bob], null);
      await row("W9.exit-pays-0-dest-other-mint", "M628", "the same exit to a token account of another mint (nothing is transferred, so it is not touched)",
        completeExitUnsafe(e, { receipt: RB, owner: bob.publicKey, destToken: other }), [bob], null);
      await row("W9.exit-pays-0-token-prog-system", "M468", "the same exit with the token program slot = the system program",
        completeExitUnsafe({ ...e, tokenProgram: SYSTEM }, { receipt: RB, owner: bob.publicKey, destToken: tok.bob }), [bob], C(PERR.invalidTokenProg));
    });
  });

  // ================= W10 every real staker leaves while the senior deficit is open: the dead shares keep a deficit (claim > sv > 0, ss = 1000).
  // A newcomer's deposit forgives it (1784 `ss <= DEAD_SHARES && claim0 > sv`, at ss == DEAD_SHARES) instead of refusing 1081.
  await guard("W10", async () => {
    if (!envB || !RA_B || !RB_B) throw new Error("no tranche B");
    const e: TrEnv = envB, RA: PublicKey = RA_B, RB: PublicKey = RB_B;
    const xa = u64(await acct(RA), RO.shares), xb = u64(await acct(RB), RO.shares);
    await sendRaw([cancelExit(BT, e.cfg, { receipt: RB, owner: bob.publicKey }), requestExit(e, { receipt: RA, owner: alice.publicKey, shares: xa }),
      requestExit(e, { receipt: RB, owner: bob.publicKey, shares: xb })], [alice, bob]);
    const ua = u64(await acct(RA), RO.unlock), ub = u64(await acct(RB), RO.unlock);
    await waitSlot(ua > ub ? ua : ub);
    await sendRaw([await completeExit(conn, e, { receipt: RA, owner: alice.publicKey, destToken: tok.alice }), await completeExit(conn, e, { receipt: RB, owner: bob.publicKey, destToken: tok.bob })], [alice, bob]);
    const b = await booksOf(e);
    check("W10.dead-share-deficit", b.ss === 1000n && b.led.sv > 0n && b.led.claim > b.led.sv && b.V === b.led.sv + b.led.jv,
      `alice (${xa}) and bob (${xb}) exited during the deficit: seniorShares ${b.ss} (the dead shares), ${showL(b.led)}`);
    const d = await depFresh(e, erin, 2_000_000n);
    await row("W10.newcomer-after-deficit-exits", "M656", `erin deposits 2 USDC into the class of only dead shares (claim ${b.led.claim} > sv ${b.led.sv}): the dead shares' deficit is forgiven`, d.ixs, d.s, null);
  });

  const failed = rows.filter((x) => !x.ok).length;
  const famSum = (p: string) => { const rs = rows.filter((x) => fam(x.id) === p); return `${p}: ${rs.filter((x) => x.ok).length}/${rs.length}${rs.some((x) => !x.ok) ? " RED" : " green"}`; };
  const summary = ["W0", "W1", "W2", "W3", "W4", "W5", "W6", "W7", "W8", "W9", "W10"].filter((p) => rows.some((x) => fam(x.id) === p)).map(famSum).join("; ");
  if (process.env.OUT_JSON) fs.writeFileSync(process.env.OUT_JSON, JSON.stringify({ abi: ABI, tranche: BT.toBase58(), rows, passed: rows.length - failed, failed, summary }, null, 1));
  console.log(`\nfamilies: ${summary}`);
  console.log(`\nBTRANCHE FINDINGS-13 E2E (ABI ${ABI}): ${rows.length - failed} ok / ${failed} failed`);
  process.exit(failed ? 1 : 0);
}
main().catch((e) => { console.error("FATAL", e?.message ?? e, (e?.logs ?? []).join("\n")); console.log(`\nBTRANCHE FINDINGS-13 E2E (ABI ${ABI}): fatal`); process.exit(1); });
